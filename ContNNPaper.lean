import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Neural networks in contact geometry
Theorem 1.1. Single-file edition. Lean and Mathlib v4.24.0.
The main declaration at the end is ContactNN.paperTheorem.
The printed proof corresponds to Paper.lean in the modular edition.
-/

/-! # Layers.lean -/
section

/-!
# ContNN. Coordinate calculations and the two architectures
The coordinates called q, p in some proofs are x, y of the paper.
Adapted from the author's existing Lean coordinate library. Only the case
s = false of the general contact predicate is used by the main theorem.
-/
/-! ## Networks -/
section
/-! Affine layers, compact tests and the necessary direction. -/
noncomputable section
open Filter Topology
namespace ContactNN
open scoped ContDiff

abbrev Vec (ι : Type) := ι → ℝ
abbrev Phase (ι : Type) := Vec ι × Vec ι × ℝ
abbrev MapE (ι : Type) := Phase ι → Phase ι
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pairing (a b : Vec ι) := ∑ i, a i * b i

def Scalar (σ : ℝ → ℝ) (f : Vec ι → ℝ) : Prop :=
  ∃ (N : ℕ) (b₀ : ℝ) (a b : Fin N → ℝ) (w : Fin N → Vec ι),
    ∀ u, f u = b₀ + ∑ i, a i * σ (pairing (w i) u + b i)

def grad (f : Vec ι → ℝ) (u : Vec ι) : Vec ι :=
  fun i => fderiv ℝ f u (Pi.single i 1)

def affine (ρ c : Vec ι → ℝ) : MapE ι := fun (q,p,z) =>
  (q, Real.exp (ρ q) • (p + z • grad ρ q) + grad c q, Real.exp (ρ q) * z + c q)

def legendre : MapE ι := fun (q,p,z) => (p, -q, z - pairing p q)
def unlegendre : MapE ι := fun (q,p,z) => (-p, q, z - pairing q p)

/-- The Boolean s is true for the strict architecture. -/
def Layer (s : Bool) (σ : ℝ → ℝ) (F : MapE ι) : Prop :=
  ∃ ρ c, Scalar σ ρ ∧ Scalar σ c ∧ (s = true → ρ = 0) ∧
    (F = affine ρ c ∨ F = unlegendre ∘ affine ρ c ∘ legendre)

inductive Net (s : Bool) (σ : ℝ → ℝ) : MapE ι → Prop
  | layer {F} : Layer s σ F → Net s σ F
  | comp {G F} : Net s σ G → Net s σ F → Net s σ (G ∘ F)

def alpha (x v : Phase ι) := v.2.2 - pairing x.2.1 v.1
def reeb : Phase ι := (0,0,1)
def pull (F : MapE ι) (x v : Phase ι) := alpha (F x) (fderiv ℝ F x v)
def Contact (s : Bool) (F : MapE ι) : Prop :=
  ∀ x, ∃ a : ℝ, 0 < a ∧ (s = true → a = 1) ∧ ∀ v, pull F x v = a * alpha x v

def Diffeo (F : MapE ι) : Prop :=
  ContDiff ℝ ∞ F ∧ ∃ G : MapE ι, ContDiff ℝ ∞ G ∧ Function.LeftInverse G F ∧
    Function.RightInverse G F

/-- Redundant first-order tests make passage to first jets explicit. -/
def Close (r : ℕ) (K : Set (Phase ι)) (ε : ℝ) (F G : MapE ι) : Prop :=
  ∀ x ∈ K, dist (F x) (G x) < ε ∧ dist (fderiv ℝ F x) (fderiv ℝ G x) < ε ∧
    ∀ j : ℕ, j ≤ r → dist (iteratedFDeriv ℝ j F x) (iteratedFDeriv ℝ j G x) < ε

def Approx (s : Bool) (σ : ℝ → ℝ) (r : ℕ) (D : Set (Phase ι)) (F : MapE ι) : Prop :=
  ∀ K, IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε → ∃ G, Net s σ G ∧ Close r K ε G F

variable {s : Bool} {σ : ℝ → ℝ} {r : ℕ} {F G : MapE ι}

omit [DecidableEq ι] in
theorem contact_comp (dg : Differentiable ℝ G) (df : Differentiable ℝ F)
    (g : Contact s G) (f : Contact s F) : Contact s (G ∘ F) := by
  intro x
  obtain ⟨a, ha, sa, fa⟩ := f x
  obtain ⟨b, hb, sb, gb⟩ := g (F x)
  refine ⟨b * a, mul_pos hb ha, fun h => by rw [sa h, sb h, one_mul], ?_⟩
  intro v
  unfold pull
  rw [fderiv_comp x (dg _) (df _)]
  change pull G (F x) (fderiv ℝ F x v) = _
  rw [gb, mul_assoc]
  all_goals exact congrArg (b * ·) (fa v)

theorem net_contact
    (base : ∀ L : MapE ι, Layer s σ L → Differentiable ℝ L ∧ Contact s L)
    (h : Net s σ F) : Differentiable ℝ F ∧ Contact s F := by
  induction h with
  | layer l => exact base _ l
  | comp _ _ g f => exact ⟨g.1.comp f.1, contact_comp g.1 f.1 g.2 f.2⟩

omit [DecidableEq ι] in
theorem alpha_reeb (x : Phase ι) : alpha x reeb = 1 := by
  simp [alpha, reeb, pairing]

omit [DecidableEq ι] in
theorem nonzero_pull (hf : Diffeo F) (x : Phase ι) : ∃ v, pull F x v ≠ 0 := by
  obtain ⟨df, G, dg, left, h⟩ := hf
  have eq : F ∘ G = id := funext h
  have d := fderiv_comp (𝕜 := ℝ) (F x)
    (df.differentiable (by simp) (G (F x))) (dg.differentiable (by simp) (F x))
  rw [eq, fderiv_id] at d
  have e := congrArg (fun L : Phase ι →L[ℝ] Phase ι => L reeb) d.symm
  change fderiv ℝ F (G (F x)) (fderiv ℝ G (F x) reeb) = reeb at e
  refine ⟨fderiv ℝ G (F x) reeb, ?_⟩
  unfold pull
  have hg := left x
  rw [hg] at e
  rw [e, alpha_reeb]
  exact one_ne_zero

omit [DecidableEq ι] in
theorem closed_contact (hf : Diffeo F) (x : Phase ι)
    (u : ℕ → MapE ι) (hc : ∀ j, Contact s (u j))
    (hx : Tendsto (fun j => u j x) atTop (𝓝 (F x)))
    (hd : Tendsto (fun j => fderiv ℝ (u j) x) atTop (𝓝 (fderiv ℝ F x))) :
    ∃ a : ℝ, 0 < a ∧ (s = true → a = 1) ∧ ∀ v, pull F x v = a * alpha x v := by
  have hp (v : Phase ι) : Tendsto (fun j => pull (u j) x v) atTop (𝓝 (pull F x v)) := by
    have hv : Tendsto (fun j => fderiv ℝ (u j) x v) atTop (𝓝 (fderiv ℝ F x v)) :=
      ((ContinuousLinearMap.apply ℝ (Phase ι) v).continuous.tendsto _).comp hd
    unfold pull alpha pairing
    refine hv.snd_nhds.snd_nhds.sub (tendsto_finset_sum _ ?_)
    intro i _
    exact (tendsto_pi_nhds.mp hx.snd_nhds.fst_nhds i).mul (tendsto_pi_nhds.mp hv.fst_nhds i)
  choose a ha hs he using fun j => hc j x
  have lim : Tendsto a atTop (𝓝 (pull F x reeb)) := by
    apply (hp reeb).congr'
    exact Eventually.of_forall fun j => by simp [he j, alpha_reeb]
  have fac (v : Phase ι) : pull F x v = pull F x reeb * alpha x v := by
    apply tendsto_nhds_unique (hp v)
    exact (lim.mul tendsto_const_nhds).congr' (Eventually.of_forall fun j => (he j v).symm)
  have nn := ge_of_tendsto lim (Eventually.of_forall fun j => (ha j).le)
  refine ⟨_, lt_of_le_of_ne nn ?_, ?_, fac⟩
  · intro e
    obtain ⟨v, hv⟩ := nonzero_pull hf x
    exact hv (by rw [fac, ← e, zero_mul])
  · intro h
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr'
      (Eventually.of_forall fun j => (hs j h).symm))

theorem necessary
    (base : ∀ L : MapE ι, Layer s σ L → Differentiable ℝ L ∧ Contact s L)
    (hf : Diffeo F) (ha : Approx s σ r Set.univ F) : Contact s F := by
  intro x
  choose u hu he using fun j : ℕ =>
    ha {x} isCompact_singleton (Set.subset_univ _) (1 / (j + 1 : ℝ)) (by positivity)
  refine closed_contact hf x u (fun j => (net_contact base (hu j)).2) ?_ ?_
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).mono fun j hj => lt_trans (he j x rfl).1 hj
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).mono fun j hj => lt_trans (he j x rfl).2.1 hj

end ContactNN
end
end

/-! ## Layers -/
section
/-! Contact identities from the directional derivatives of coordinate functions. -/
noncomputable section
namespace ContactNN

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ} {s : Bool}

/-- Only the first and last components of each differential enter the contact identity. -/
structure LayerCalculus (ι : Type) [Fintype ι] [DecidableEq ι] (σ : ℝ → ℝ) : Prop where
  affine_rule : ∀ ρ c : Vec ι → ℝ, Scalar σ ρ → Scalar σ c →
    Differentiable ℝ (affine ρ c) ∧ ∀ x v : Phase ι,
      (fderiv ℝ (affine ρ c) x v).1 = v.1 ∧
      (fderiv ℝ (affine ρ c) x v).2.2 =
        Real.exp (ρ x.1) * (v.2.2 + x.2.2 * fderiv ℝ ρ x.1 v.1) + fderiv ℝ c x.1 v.1
  legendre_rule : Differentiable ℝ (legendre (ι := ι)) ∧ ∀ x v : Phase ι,
    (fderiv ℝ legendre x v).1 = v.2.1 ∧
    (fderiv ℝ legendre x v).2.2 =
      v.2.2 - (pairing v.2.1 x.1 + pairing x.2.1 v.1)
  unlegendre_rule : Differentiable ℝ (unlegendre (ι := ι)) ∧ ∀ x v : Phase ι,
    (fderiv ℝ unlegendre x v).1 = -v.2.1 ∧
    (fderiv ℝ unlegendre x v).2.2 =
      v.2.2 - (pairing v.1 x.2.1 + pairing x.1 v.2.1)

theorem grad_pair (f : Vec ι → ℝ) (u v : Vec ι) :
    pairing (grad f u) v = fderiv ℝ f u v := by
  calc
    _ = ∑ i, fderiv ℝ f u (Pi.single i (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : (Pi.single i (v i) : Vec ι) = v i • (Pi.single i 1 : Vec ι) := by
        rw [← Pi.single_smul]
        simp
      rw [h, map_smul, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

omit [DecidableEq ι] in
private theorem pair_comm (a b : Vec ι) : pairing a b = pairing b a := by
  simp [pairing, mul_comm]

theorem layer_base (h : LayerCalculus ι σ) (F : MapE ι)
    (l : Layer s σ F) : Differentiable ℝ F ∧ Contact s F := by
  obtain ⟨ρ,c,hr,hc,hs,hF⟩ := l
  obtain ⟨da,ha⟩ := h.affine_rule ρ c hr hc
  have ca : Contact s (affine ρ c) := by
    intro x
    refine ⟨Real.exp (ρ x.1), Real.exp_pos _, fun e => by simp [hs e], ?_⟩
    intro v
    unfold pull alpha
    rw [(ha x v).1, (ha x v).2, ← grad_pair, ← grad_pair]
    simp only [affine, pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rcases hF with rfl | rfl
  · exact ⟨da,ca⟩
  obtain ⟨dl,hl⟩ := h.legendre_rule
  obtain ⟨du,hu⟩ := h.unlegendre_rule
  have cl : Contact s (legendre (ι := ι)) := by
    intro x
    refine ⟨1, one_pos, fun _ => rfl, ?_⟩
    intro v
    unfold pull alpha
    rw [(hl x v).1, (hl x v).2, pair_comm v.2.1]
    simp only [legendre, pairing, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  have cu : Contact s (unlegendre (ι := ι)) := by
    intro x
    refine ⟨1, one_pos, fun _ => rfl, ?_⟩
    intro v
    unfold pull alpha
    rw [(hu x v).1, (hu x v).2, pair_comm v.1]
    simp only [unlegendre, pairing, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  exact ⟨du.comp (da.comp dl), contact_comp du (da.comp dl) cu (contact_comp da dl ca cl)⟩

end ContactNN
end
end

/-! ## Legendre -/
section
/-! Derivatives of the two strict Legendre transformations. -/
namespace ContactNN
variable {ι : Type} [Fintype ι]

private theorem pairing_diff {u w : Phase ι → Vec ι} {U W : Phase ι →L[ℝ] Vec ι}
    {x : Phase ι} (hu : HasFDerivAt u U x) (hw : HasFDerivAt w W x) :
    ∃ D : Phase ι →L[ℝ] ℝ, HasFDerivAt (fun y => pairing (u y) (w y)) D x ∧
    ∀ v, D v = pairing (U v) (w x) + pairing (u x) (W v) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) i (u x)).comp x hu).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) i (w x)).comp x hw))
  refine ⟨_, h, ?_⟩
  intro v
  simp only [pairing, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm, mul_comm (w x i)]

theorem legendre_rule : Differentiable ℝ (legendre (ι := ι)) ∧ ∀ x v : Phase ι,
    (fderiv ℝ legendre x v).1 = v.2.1 ∧
    (fderiv ℝ legendre x v).2.2 =
      v.2.2 - (pairing v.2.1 x.1 + pairing x.2.1 v.1) := by
  constructor <;> intro x <;> have h := hasFDerivAt_id (𝕜 := ℝ) x
  all_goals
    obtain ⟨D,hd,he⟩ := pairing_diff h.snd.fst h.fst
    have H := h.snd.fst.prodMk (h.fst.fun_neg.prodMk (h.snd.snd.fun_sub hd))
  · exact H.differentiableAt
  · intro v
    change HasFDerivAt legendre _ x at H
    rw [H.fderiv]
    exact ⟨rfl, congrArg (v.2.2 - ·) (he v)⟩

theorem unlegendre_rule : Differentiable ℝ (unlegendre (ι := ι)) ∧ ∀ x v : Phase ι,
    (fderiv ℝ unlegendre x v).1 = -v.2.1 ∧
    (fderiv ℝ unlegendre x v).2.2 =
      v.2.2 - (pairing v.1 x.2.1 + pairing x.1 v.2.1) := by
  constructor <;> intro x <;> have h := hasFDerivAt_id (𝕜 := ℝ) x
  all_goals
    obtain ⟨D,hd,he⟩ := pairing_diff h.fst h.snd.fst
    have H := h.snd.fst.fun_neg.prodMk (h.fst.prodMk (h.snd.snd.fun_sub hd))
  · exact H.differentiableAt
  · intro v
    change HasFDerivAt unlegendre _ x at H
    rw [H.fderiv]
    exact ⟨rfl, congrArg (v.2.2 - ·) (he v)⟩

end ContactNN
end

/-! ## Affine -/
section
noncomputable section
namespace ContactNN

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ}

omit [DecidableEq ι] in
theorem scalar_regular (hσ : ContDiff ℝ 2 σ) {f : Vec ι → ℝ} (h : Scalar σ f) :
    ContDiff ℝ 2 f := by
  obtain ⟨N,b₀,a,b,w,h⟩ := h
  rw [funext h]
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul contDiff_const
  apply hσ.comp
  apply ContDiff.add _ contDiff_const
  unfold pairing
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul contDiff_const
  exact (ContinuousLinearMap.proj j : Vec ι →L[ℝ] ℝ).contDiff

theorem grad_diff {f : Vec ι → ℝ} (h : ContDiff ℝ 2 f) : Differentiable ℝ (grad f) := by
  apply differentiable_pi.mpr
  intro i
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by decide)
  exact (hd.differentiable le_rfl).clm_apply (differentiable_const _)

private theorem exp_deriv (x : ℝ) :
    HasFDerivAt Real.exp (Real.exp x • ContinuousLinearMap.id ℝ ℝ) x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  apply Metric.eventually_nhds_iff.mpr
  have hx := Real.exp_pos x
  refine ⟨min 1 (c / Real.exp x), lt_min one_pos (div_pos hc hx), ?_⟩
  intro y hy
  rw [dist_zero_right, Real.norm_eq_abs] at hy
  obtain ⟨hy1, hy2⟩ := lt_min_iff.mp hy
  have hxy := (lt_div_iff₀ hx).mp hy2
  simp only [Real.norm_eq_abs, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Real.exp_add]
  rw [show Real.exp x * Real.exp y - Real.exp x - Real.exp x * y =
        Real.exp x * (Real.exp y - 1 - y) by ring, abs_mul, abs_of_pos hx]
  calc
    _ ≤ Real.exp x * y^2 := mul_le_mul_of_nonneg_left
      (Real.abs_exp_sub_one_sub_id_le hy1.le) hx.le
    _ = (|y| * Real.exp x) * |y| := by rw [mul_comm |y|, mul_assoc, ← sq, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hxy.le (abs_nonneg _)

theorem affine_rule (hσ : ContDiff ℝ 2 σ) (ρ c : Vec ι → ℝ) (hr : Scalar σ ρ)
    (hc : Scalar σ c) :
    Differentiable ℝ (affine ρ c) ∧ ∀ x v : Phase ι,
      (fderiv ℝ (affine ρ c) x v).1 = v.1 ∧
      (fderiv ℝ (affine ρ c) x v).2.2 =
        Real.exp (ρ x.1) * (v.2.2 + x.2.2 * fderiv ℝ ρ x.1 v.1) + fderiv ℝ c x.1 v.1 := by
  have dq : Differentiable ℝ (fun x : Phase ι => x.1) := differentiable_fst
  have dp : Differentiable ℝ (fun x : Phase ι => x.2.1) := differentiable_fst.comp differentiable_snd
  have dz : Differentiable ℝ (fun x : Phase ι => x.2.2) := differentiable_snd.comp differentiable_snd
  have cr := scalar_regular hσ hr
  have cc := scalar_regular hσ hc
  have dr := cr.differentiable (by decide)
  have dc := cc.differentiable (by decide)
  have de : Differentiable ℝ Real.exp := fun x => (exp_deriv x).differentiableAt
  have dl := de.comp (dr.comp dq)
  have dP := (dl.smul (dp.add (dz.smul ((grad_diff cr).comp dq)))).add ((grad_diff cc).comp dq)
  have dZ := (dl.mul dz).add (dc.comp dq)
  refine ⟨dq.prodMk (dP.prodMk dZ), ?_⟩
  intro x v
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  have a := h.fst
  have b := (dP x).hasFDerivAt
  have d := (((exp_deriv (ρ x.1)).comp x (((dr x.1).hasFDerivAt).comp x a)).mul
    h.snd.snd).add ((dc x.1).hasFDerivAt.comp x a)
  have eq := (a.prodMk (b.prodMk d)).fderiv
  change fderiv ℝ (affine ρ c) x = _ at eq
  rw [eq]
  refine ⟨rfl, ?_⟩
  change Real.exp (ρ x.1) * v.2.2 + x.2.2 * (Real.exp (ρ x.1) * fderiv ℝ ρ x.1 v.1) +
    fderiv ℝ c x.1 v.1 = _
  ring

theorem layer_calculus (hσ : ContDiff ℝ 2 σ) : LayerCalculus ι σ :=
  ⟨affine_rule hσ, legendre_rule, unlegendre_rule⟩

theorem contact_layer (hσ : ContDiff ℝ 2 σ) (L : MapE ι) {s : Bool} (l : Layer s σ L) :
    Differentiable ℝ L ∧ Contact s L := layer_base (layer_calculus hσ) L l

end ContactNN
end
end

/-! ## Factor -/
section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] {F : MapE ι} {s : Bool}

/-- The factor in the pointwise contact condition is automatically smooth. -/
theorem smooth_factor (h : Diffeo F) :
    Contact s F ↔ ∃ a : Phase ι → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 < a x) ∧
      (s = true → ∀ x, a x = 1) ∧ ∀ x v, pull F x v = a x * alpha x v := by
  constructor
  · intro hc
    let a := fun x => pull F x reeb
    have ha : ∀ x, 0 < a x ∧ (s = true → a x = 1) ∧
        ∀ v, pull F x v = a x * alpha x v := by
      intro x
      obtain ⟨b,hb,sb,eb⟩ := hc x
      have e : a x = b := by simp [a, eb, alpha_reeb]
      rw [e]
      exact ⟨hb,sb,eb⟩
    refine ⟨a,?_,fun x => (ha x).1,fun hs x => (ha x).2.1 hs,fun x => (ha x).2.2⟩
    have hd : ContDiff ℝ ∞ (fderiv ℝ F) := h.1.fderiv_right (by simp)
    have hr := hd.clm_apply (contDiff_const (c := reeb))
    apply ContDiff.sub hr.snd.snd
    unfold pairing
    apply ContDiff.sum
    intro i _
    have hp : ContDiff ℝ ∞ (fun u : Vec ι => u i) :=
      (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).contDiff
    exact (hp.comp h.1.snd.fst).mul (hp.comp hr.fst)
  · rintro ⟨a,_,ha,sa,ea⟩ x
    exact ⟨a x, ha x, fun hs => sa hs x, ea x⟩

end ContactNN
end

/-! ## Regularity -/
section
/-! Regularity of the actual networks used as approximants. -/
namespace ContactNN
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ} {s : Bool}
variable {r : WithTop ℕ∞}

omit [DecidableEq ι] in
theorem Scalar.regular {f : Vec ι → ℝ} (h : Scalar σ f) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r f := by
  obtain ⟨N,b₀,a,b,w,h⟩ := h
  rw [funext h]
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul contDiff_const
  apply hσ.comp
  apply ContDiff.add _ contDiff_const
  unfold pairing
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (contDiff_apply ℝ ℝ j)

theorem grad_regular {f : Vec ι → ℝ} (h : ContDiff ℝ (r+1) f) :
    ContDiff ℝ r (grad f) := by
  apply contDiff_pi.mpr
  intro i
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

omit [DecidableEq ι] in
private theorem bilinear_regular {f g : Phase ι → Vec ι} (hf : ContDiff ℝ r f)
    (hg : ContDiff ℝ r g) : ContDiff ℝ r (fun x => pairing (f x) (g x)) := by
  unfold pairing
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp hf).mul ((contDiff_apply ℝ ℝ i).comp hg)

theorem regular_net {F : MapE ι} (hσ : ContDiff ℝ (r+1) σ) (H : Net s σ F) :
    ContDiff ℝ r F := by
  induction H with
  | comp _ _ hg hf => exact hg.comp hf
  | layer h =>
    obtain ⟨ρ,c,hρ,hc,_,hF⟩ := h
    have h : ContDiff ℝ r (id : Phase ι → Phase ι) := contDiff_id
    have hσ' : ContDiff ℝ r σ := hσ.of_le le_self_add
    have hl := (((hρ.regular hσ').comp h.fst).exp)
    have dp := (hl.smul (h.snd.fst.add
      (h.snd.snd.smul ((grad_regular (hρ.regular hσ)).comp h.fst)))).add
      ((grad_regular (hc.regular hσ)).comp h.fst)
    have dz := (hl.mul h.snd.snd).add ((hc.regular hσ').comp h.fst)
    have ha : ContDiff ℝ r (affine ρ c) := h.fst.prodMk (dp.prodMk dz)
    rcases hF with rfl | rfl
    · exact ha
    have dl : ContDiff ℝ r (legendre (ι := ι)) :=
      h.snd.fst.prodMk (h.fst.neg.prodMk (h.snd.snd.sub (bilinear_regular h.snd.fst h.fst)))
    have du : ContDiff ℝ r (unlegendre (ι := ι)) :=
      h.snd.fst.neg.prodMk (h.fst.prodMk (h.snd.snd.sub (bilinear_regular h.fst h.snd.fst)))
    exact du.comp (ha.comp dl)

end ContactNN
end
section
/-! ## Explicit contact lifts and their inverses -/
noncomputable section
namespace ContactNN
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ}
  {s : Bool} {F : MapE ι} {r : WithTop ℕ∞}

def liftMap (pSide : Bool) (ρ c : Vec ι → ℝ) : MapE ι :=
  if pSide then unlegendre ∘ affine ρ c ∘ legendre else affine ρ c
omit [DecidableEq ι] in
theorem legPairInverse :
    Function.LeftInverse (unlegendre (ι := ι)) legendre ∧
    Function.RightInverse (unlegendre (ι := ι)) legendre := by
  constructor <;> rintro ⟨q,p,z⟩ <;> simp [unlegendre,legendre,pairing,Finset.sum_neg_distrib]

def undoAffine (ρ c : Vec ι → ℝ) : MapE ι := fun (q,p,z) =>
  let u := Real.exp (-ρ q)
  let w := u * (z - c q)
  (q, u • (p - grad c q) - w • grad ρ q, w)

omit [Fintype ι] in
theorem undoAffine_spec (ρ c : Vec ι → ℝ) :
    Function.LeftInverse (undoAffine ρ c) (affine ρ c) ∧
    Function.RightInverse (undoAffine ρ c) (affine ρ c) := by
  constructor <;> rintro ⟨q,p,z⟩ <;>
    simp only [undoAffine, affine, add_sub_cancel_right, sub_add_cancel, smul_smul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, add_neg_cancel, Real.exp_zero,
      one_smul, one_mul]

def undoLift (side : Bool) (ρ c : Vec ι → ℝ) : MapE ι :=
  if side then unlegendre ∘ undoAffine ρ c ∘ legendre else undoAffine ρ c

theorem undoLift_spec (side : Bool) (ρ c : Vec ι → ℝ) :
    Function.LeftInverse (undoLift side ρ c) (liftMap side ρ c) ∧
    Function.RightInverse (undoLift side ρ c) (liftMap side ρ c) := by
  cases side
  · exact undoAffine_spec ρ c
  obtain ⟨l,u⟩ := legPairInverse (ι := ι)
  obtain ⟨a,b⟩ := undoAffine_spec ρ c
  exact ⟨u.leftInverse.comp (a.comp l), l.rightInverse.comp (b.comp u)⟩

omit [DecidableEq ι] in
private theorem pairNegRight (p q : Vec ι) : pairing p (-q) = -pairing p q := by
  simp [pairing,Finset.sum_neg_distrib]

theorem undoPFormula (ρ c : Vec ι → ℝ) (q p : Vec ι) (z : ℝ) :
    undoLift true ρ c (q,p,z) =
      let w := Real.exp (-ρ p) * (z - pairing p q - c p)
      let Q := Real.exp (-ρ p) • (q + grad c p) + w • grad ρ p
      (Q, p, w + pairing p Q) := by
  dsimp [undoLift, unlegendre, legendre, undoAffine]
  rw [show -q - grad c p = -(q + grad c p) by rw [neg_add, sub_eq_add_neg],
    smul_neg, sub_eq_add_neg (-(Real.exp (-ρ p) • _)), ← neg_add,neg_neg]
  rw [pairNegRight, sub_neg_eq_add]

theorem pLayerFormula (ρ c : Vec ι → ℝ) (q p : Vec ι) (z : ℝ) :
    liftMap true ρ c (q,p,z) =
      let w := z - pairing p q
      let Q := Real.exp (ρ p) • (q - w • grad ρ p) - grad c p
      (Q, p, Real.exp (ρ p) * w + c p + pairing p Q) := by
  dsimp [liftMap, unlegendre, legendre, affine]
  have sw (a b : Vec ι) : -a + b = -(a - b) := by rw [neg_add_eq_sub,neg_sub]
  rw [sw q, smul_neg, sw, neg_neg, pairNegRight, sub_neg_eq_add]

omit [DecidableEq ι] in
private theorem pairingCont {f g : Phase ι → Vec ι} (hf : ContDiff ℝ r f)
    (hg : ContDiff ℝ r g) : ContDiff ℝ r (fun x => pairing (f x) (g x)) := by
  unfold pairing
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp hf).mul ((contDiff_apply ℝ ℝ i).comp hg)

theorem undoLift_regular (side : Bool) {ρ c : Vec ι → ℝ} (hr : ContDiff ℝ (r+1) ρ)
    (hc : ContDiff ℝ (r+1) c) : ContDiff ℝ r (undoLift side ρ c) := by
  have h : ContDiff ℝ r (id : Phase ι → Phase ι) := contDiff_id
  have dl : ContDiff ℝ r (legendre (ι := ι)) :=
    h.snd.fst.prodMk (h.fst.neg.prodMk (h.snd.snd.sub (pairingCont h.snd.fst h.fst)))
  have du : ContDiff ℝ r (unlegendre (ι := ι)) :=
    h.snd.fst.neg.prodMk (h.fst.prodMk (h.snd.snd.sub (pairingCont h.fst h.snd.fst)))
  have er := (((hr.of_le (show r ≤ r+1 from le_self_add)).comp h.fst).neg).exp
  have dZ := er.mul (h.snd.snd.sub ((hc.of_le le_self_add).comp h.fst))
  have dP := (er.smul (h.snd.fst.sub ((grad_regular hc).comp h.fst))).sub
    (dZ.smul ((grad_regular hr).comp h.fst))
  have A : ContDiff ℝ r (undoAffine ρ c) := h.fst.prodMk (dP.prodMk dZ)
  cases side
  · exact A
  · exact du.comp (A.comp dl)

theorem L12 (hσ : ContDiff ℝ (r+1) σ) (hF : Net s σ F) :
    ContDiff ℝ r F ∧ ∃ G, ContDiff ℝ r G ∧ Function.LeftInverse G F ∧
      Function.RightInverse G F := by
  refine ⟨regular_net hσ hF, ?_⟩
  induction hF with
  | layer h =>
    obtain ⟨ρ,c,hr,hc,_,h⟩ := h
    have test (b : Bool) := undoLift_regular b (hr.regular hσ) (hc.regular hσ)
    rcases h with rfl|rfl
    · exact ⟨_, test false, undoLift_spec false ρ c⟩
    · exact ⟨_, test true, undoLift_spec true ρ c⟩
  | comp _ _ hG hF =>
    obtain ⟨g,dg,lg,rg⟩ := hG
    obtain ⟨f,df,lf,rf⟩ := hF
    exact ⟨_, df.comp dg, lg.comp lf, rg.comp rf⟩

end ContactNN
end
end
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ} {s : Bool} {r : ℕ} {F : MapE ι}
theorem necessity (hσ : ContDiff ℝ 2 σ) {F : MapE ι} (hf : Diffeo F)
    (a : Approx s σ r Set.univ F) : Contact s F :=
  necessary (layer_base (layer_calculus hσ)) hf a
/-- Regularity and the contact identity for every finite composition of layers. -/
theorem L1 (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (h : Net s σ F) : ContDiff ℝ r F ∧ Contact s F := by
  have h₂ : ContDiff ℝ 2 σ := hσ.of_le (by exact_mod_cast Nat.succ_le_succ hr)
  exact ⟨regular_net hσ h, (net_contact (layer_base (layer_calculus h₂)) h).2⟩

/-- Equations for the two width-one layers of (3.2), with the output bias retained. -/
def ridge (σ : ℝ → ℝ) (c a : ℝ) (w : Vec ι) (b : ℝ) : Vec ι → ℝ :=
  fun x => c + a * σ (pairing w x + b)

inductive One (σ : ℝ → ℝ) : MapE ι → Prop
  | A (c a : ℝ) (w : Vec ι) (b : ℝ) : One σ (affine (ridge σ c a w b) 0)
  | B (c a : ℝ) (w : Vec ι) (b : ℝ) :
      One σ (unlegendre ∘ affine 0 (ridge σ c a w b) ∘ legendre)
  | comp {G F} : One σ G → One σ F → One σ (G ∘ F)

omit [DecidableEq ι] in
theorem ridge_scalar (σ : ℝ → ℝ) (c a : ℝ) (w : Vec ι) (b : ℝ) :
    Scalar σ (ridge σ c a w b) :=
  ⟨1,c,fun _ => a,fun _ => b,fun _ => w,fun x => by simp [ridge]⟩

omit [DecidableEq ι] in
theorem zero_scalar (σ : ℝ → ℝ) : Scalar (ι := ι) σ 0 :=
  ⟨0,0,0,0,0,fun x => by simp⟩

theorem One.full (h : One σ F) : Net false σ F := by
  induction h with
  | A c a w b => exact .layer ⟨_,_,ridge_scalar _ _ _ _ _,zero_scalar _,by simp,.inl rfl⟩
  | B c a w b => exact .layer ⟨_,_,zero_scalar _,ridge_scalar _ _ _ _ _,by simp,.inr rfl⟩
  | comp _ _ hg hf => exact .comp hg hf

def Nonaffine (σ : ℝ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ x, σ x = a * x + b

end ContactNN
end
end

/-! # Hamiltonian.lean -/
section

/-! # The contact Hamiltonian and its vector field in coordinates. -/
noncomputable section
namespace ContactNN
open scoped ContDiff
abbrev Ham (ι : Type) := Phase ι → ℝ
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def dq (f : Phase ι → ℝ) (x : Phase ι) (i : ι) : ℝ :=
  deriv (fun t => f (Function.update x.1 i t, x.2)) (x.1 i)

def dp (f : Phase ι → ℝ) (x : Phase ι) (i : ι) : ℝ :=
  deriv (fun t => f (x.1, Function.update x.2.1 i t, x.2.2)) (x.2.1 i)

def dz (f : Phase ι → ℝ) (x : Phase ι) : ℝ :=
  deriv (fun t => f (x.1, x.2.1, t)) x.2.2

def eulerP (f : Phase ι → ℝ) (x : Phase ι) : ℝ :=
  ∑ i, x.2.1 i * dp f x i
def SmoothH (s : Bool) (f : Ham ι) : Prop :=
  ContDiff ℝ ∞ f ∧ (s = true → ∀ q p z, f (q,p,z) = f (q,p,0))
def field (f : Ham ι) (x : Phase ι) : Phase ι :=
  (-dp f x, dq f x + dz f x • x.2.1, f x - eulerP f x)

theorem alpha_field (f : Ham ι) (x : Phase ι) : alpha x (field f x) = f x := by
  simp [field,alpha,pairing,eulerP,Finset.sum_neg_distrib]

def dalpha (v w : Phase ι) : ℝ := pairing v.1 w.2.1 - pairing w.1 v.2.1

def differential (f : Ham ι) (x v : Phase ι) :=
  pairing (dq f x) v.1 + pairing (dp f x) v.2.1 + dz f x * v.2.2

theorem cartan (f : Ham ι) (x v : Phase ι) :
    differential f x v + dalpha (field f x) v = dz f x * alpha x v := by
  have pc (a b : Vec ι) : pairing a b = pairing b a := by simp [pairing,mul_comm]
  simp only [differential,dalpha,field,alpha]
  rw [pc v.1]
  simp only [pairing, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_mul,
    smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring
private theorem h7_right (a : Vec ι) (i : ι) :
    pairing a (Pi.single i 1) = a i := by
  simp [pairing, Pi.single_apply]

private theorem h7_left (a : Vec ι) (i : ι) :
    pairing (Pi.single i 1) a = a i := by
  simp [pairing, Pi.single_apply]

/- The two contact equations determine each vector. -/
omit [DecidableEq ι] in
theorem contact_ext (x u w : Phase ι) (ha : alpha x u = alpha x w)
    (hb : ∀ v, dalpha u v = dalpha w v) : u = w := by
  classical
  have q : u.1 = w.1 := by
    funext i
    simpa [dalpha, h7_right, show ∀ a : Vec ι, pairing 0 a = 0 by simp [pairing]]
      using hb (0, Pi.single i 1, 0)
  have p : u.2.1 = w.2.1 := by
    funext i
    simpa [dalpha, h7_left, show ∀ a : Vec ι, pairing a 0 = 0 by simp [pairing]]
      using hb (Pi.single i 1, 0, 0)
  exact Prod.ext q (Prod.ext p (by simpa [alpha,q] using ha))

omit [DecidableEq ι] in
theorem reeb_unique (x u : Phase ι) :
    (alpha x u = 1 ∧ ∀ v, dalpha u v = 0) ↔ u = reeb := by
  have h (v : Phase ι) : dalpha reeb v = 0 := by simp [dalpha,reeb,pairing]
  constructor
  · rintro ⟨ha,hb⟩
    exact contact_ext x u reeb (ha.trans (alpha_reeb x).symm)
      (fun v => (hb v).trans (h v).symm)
  · rintro rfl
    exact ⟨alpha_reeb x,h⟩

theorem L15 (f : Ham ι) (x u : Phase ι) (a : ℝ) :
    (alpha x u = f x ∧ ∀ v, differential f x v + dalpha u v = a * alpha x v) ↔
      u = field f x ∧ a = dz f x := by
  constructor
  · rintro ⟨ha,hb⟩
    have h : dz f x = a := by
      simpa [differential,dalpha,alpha,reeb,pairing] using hb reeb
    refine ⟨contact_ext x u _ (ha.trans (alpha_field f x).symm) ?_,h.symm⟩
    intro v
    apply add_left_cancel (a := differential f x v)
    rw [hb,cartan,h]
  · rintro ⟨rfl,rfl⟩
    exact ⟨alpha_field f x, cartan f x⟩
omit [DecidableEq ι] in
private theorem h7_along (f : Ham ι) (hf : Differentiable ℝ f) (x w : Phase ι) (u : ℝ) :
    deriv (fun t => f (x + (t - u) • w)) u = fderiv ℝ f x w := by
  have dl : HasDerivAt (fun t => x + (t - u) • w) w u := by
    simpa using (((hasDerivAt_id' u).sub_const u).smul_const w).const_add x
  have d := (hf _).hasFDerivAt.comp_hasDerivAt _ dl
  simp only [sub_self,zero_smul,add_zero] at d
  exact d.deriv

omit [Fintype ι] in
private theorem h7_update (u : Vec ι) (i : ι) (t : ℝ) :
    Function.update u i t = u + (t - u i) • (Pi.single i 1 : Vec ι) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem h7_dq (f : Ham ι) (hf : Differentiable ℝ f) (x : Phase ι) (i : ι) :
    dq f x i = fderiv ℝ f x (Pi.single i 1,0,0) := by
  obtain ⟨q,p,z⟩ := x
  rw [← h7_along f hf _ _ (q i)]
  simp [dq,h7_update,Prod.smul_mk,Prod.mk_add_mk]

theorem h7_dp (f : Ham ι) (hf : Differentiable ℝ f) (x : Phase ι) (i : ι) :
    dp f x i = fderiv ℝ f x (0,Pi.single i 1,0) := by
  obtain ⟨q,p,z⟩ := x
  rw [← h7_along f hf _ _ (p i)]
  simp [dp,h7_update,Prod.smul_mk,Prod.mk_add_mk]

omit [DecidableEq ι] in
theorem h7_dz (f : Ham ι) (hf : Differentiable ℝ f) (x : Phase ι) :
    dz f x = fderiv ℝ f x reeb := by
  obtain ⟨q,p,z⟩ := x
  rw [← h7_along f hf _ _ z]
  simp [dz,reeb,Prod.smul_mk,Prod.mk_add_mk]

theorem field_smooth {f : Ham ι} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (field f) := by
  have df := hf.differentiable (by simp)
  have df' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have dq' : ContDiff ℝ ∞ (dq f) := by
    refine contDiff_pi.mpr fun i => ?_
    simp_rw [h7_dq f df]
    exact df'.clm_apply contDiff_const
  have dp' : ContDiff ℝ ∞ (dp f) := by
    refine contDiff_pi.mpr fun i => ?_
    simp_rw [h7_dp f df]
    exact df'.clm_apply contDiff_const
  have dz' : ContDiff ℝ ∞ (dz f) := by
    rw [show dz f = fun x => fderiv ℝ f x reeb from funext (h7_dz f df)]
    exact df'.clm_apply contDiff_const
  have pe : ContDiff ℝ ∞ (fun x : Phase ι => x.2.1) := contDiff_id.snd.fst
  have ep : ContDiff ℝ ∞ (eulerP f) := by
    unfold eulerP
    apply ContDiff.sum
    intro i _
    exact (contDiff_pi.mp pe i).mul (contDiff_pi.mp dp' i)
  exact dp'.neg.prodMk ((dq'.add (dz'.smul pe)).prodMk (hf.sub ep))
private theorem h7_lin (A : Phase ι →L[ℝ] ℝ) (u : Vec ι) :
    pairing (fun i => A (Pi.single i 1,0,0)) u = A (u,0,0) ∧
    pairing (fun i => A (0,Pi.single i 1,0)) u = A (0,u,0) := by
  have h (B : Vec ι →L[ℝ] ℝ) :
      pairing (fun i => B (Pi.single i 1)) u = B u := by
    calc
      _ = ∑ i, B (Pi.single i (u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have e : (Pi.single i (u i) : Vec ι) = u i • (Pi.single i 1 : Vec ι) := by
          rw [← Pi.single_smul]
          simp
        rw [e,map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  let B : Vec ι →L[ℝ] Phase ι := (ContinuousLinearMap.id ℝ (Vec ι)).prod (0 : Vec ι →L[ℝ] Vec ι × ℝ)
  let C : Vec ι →L[ℝ] Phase ι := (0 : Vec ι →L[ℝ] Vec ι).prod
    ((ContinuousLinearMap.id ℝ (Vec ι)).prod (0 : Vec ι →L[ℝ] ℝ))
  exact ⟨h (A.comp B), h (A.comp C)⟩

theorem derivative_formula {f : Ham ι} (hf : Differentiable ℝ f) (x v : Phase ι) :
    differential f x v = fderiv ℝ f x v := by
  let A := fderiv ℝ f x
  have q : dq f x = fun i => A (Pi.single i 1,0,0) := funext (h7_dq f hf x)
  have p : dp f x = fun i => A (0,Pi.single i 1,0) := funext (h7_dp f hf x)
  unfold differential
  rw [q,p,(h7_lin A _).1,(h7_lin A _).2,h7_dz f hf, mul_comm]
  change A _ + A _ + v.2.2 * A reeb = A v
  rw [← smul_eq_mul,← map_smul,← map_add,← map_add]
  simp [Prod.mk_add_mk,Prod.smul_mk,reeb]

end ContactNN
end
end

/-! # LinearPath.lean -/
section

/-!
# Linear symplectic paths

We fix the vectors of a finite basis one by one. This implements the
fixed-subspace induction without a separate rank argument.
-/
noncomputable section

namespace ContNN.LinearPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nondegenerate skew form. -/
structure Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  skew : ∀ x y, pair x y = -pair y x
  separates : Function.Injective pair

variable (Ω : Form E)

theorem diagonal (x : E) : Ω.pair x x = 0 := by
  have h := Ω.skew x x
  linarith

def Preserves (A : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, Ω.pair (A x) (A y) = Ω.pair x y

def transvection (v : E) (c : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (c • Ω.pair.flip v).smulRight v

theorem transvection_apply (v : E) (c : ℝ) (x : E) :
    transvection Ω v c x = x + (c * Ω.pair x v) • v := rfl

theorem preserves_transvection (v : E) (c : ℝ) :
    Preserves Ω (transvection Ω v c) := by
  intro x y
  simp only [transvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, diagonal]
  rw [Ω.skew v y]
  ring

theorem inverse_transvection (v : E) (c : ℝ) (x : E) :
    transvection Ω v (-c) (transvection Ω v c x) = x := by
  have hv : Ω.pair (transvection Ω v c x) v = Ω.pair x v := by
    rw [transvection_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, diagonal, smul_zero, add_zero]
  rw [transvection_apply Ω v (-c), hv, transvection_apply, neg_mul,
    neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- Exactly the finite products, including the empty product. -/
inductive Word : (E →ₗ[ℝ] E) → Prop
  | empty : Word LinearMap.id
  | step {A} (v : E) (c : ℝ) : Word A → Word ((transvection Ω v c).comp A)

private theorem peel (A : E →ₗ[ℝ] E) (v : E) (c : ℝ)
    (h : Word Ω ((transvection Ω v c).comp A)) : Word Ω A := by
  have hh := Word.step v (-c) h
  have he : (transvection Ω v (-c)).comp ((transvection Ω v c).comp A) = A := by
    apply LinearMap.ext
    intro q
    exact inverse_transvection Ω v c (A q)
  rwa [he] at hh

private theorem injective_of_preserves (A : E →ₗ[ℝ] E) (h : Preserves Ω A) :
    Function.Injective A := by
  intro x y hxy
  apply Ω.separates
  apply LinearMap.ext
  intro z
  rw [← h x z, ← h y z, hxy]

variable [FiniteDimensional ℝ E]

private theorem witness (A : E →ₗ[ℝ] E) (h : Preserves Ω A)
    (q : E) (hne : A q ≠ q) : ∃ z, Ω.pair q (A z - z) ≠ 0 := by
  by_contra hf
  apply hne
  apply Ω.separates
  apply LinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective
    (injective_of_preserves Ω A h) w
  have hz : Ω.pair q (A z - z) = 0 := by
    by_contra hn
    exact hf ⟨z, hn⟩
  rw [map_sub, sub_eq_zero] at hz
  rw [h q z, hz]

private theorem common_witness (A : E →ₗ[ℝ] E) (h : Preserves Ω A)
    (x : E) (hx : A x ≠ x) :
    ∃ z, Ω.pair x (A z - z) ≠ 0 ∧ Ω.pair (A x) (A z - z) ≠ 0 := by
  obtain ⟨u, hu⟩ := witness Ω A h x hx
  obtain ⟨v, hv⟩ := witness Ω A h (A x) (fun h' => hx (injective_of_preserves Ω A h h'))
  by_cases h₁ : Ω.pair (A x) (A u - u) = 0
  · by_cases h₂ : Ω.pair x (A v - v) = 0
    · refine ⟨u + v, ?_, ?_⟩ <;>
        rw [map_add, add_sub_add_comm, map_add]
      · rwa [h₂, add_zero]
      · rwa [h₁, zero_add]
    · exact ⟨v, h₂, hv⟩
  · exact ⟨u, hu, h₁⟩

/-- A correction preserving the form and every previously fixed vector. -/
private def Corrects (A B : E →ₗ[ℝ] E) : Prop :=
  Preserves Ω B ∧ (∀ w, A w = w → B w = w) ∧ (Word Ω B → Word Ω A)

omit [FiniteDimensional ℝ E] in
private theorem adjust (A : E →ₗ[ℝ] E) (h : Preserves Ω A) (v : E) (c : ℝ)
    (hv : ∀ w, A w = w → Ω.pair w v = 0) :
    Corrects Ω A ((transvection Ω v c).comp A) := by
  refine ⟨fun x y => (preserves_transvection Ω v c (A x) (A y)).trans (h x y),
    ?_, peel Ω A v c⟩
  intro w hw
  simp only [LinearMap.comp_apply, hw, transvection_apply, hv w hw, mul_zero,
    zero_smul, add_zero]

omit [FiniteDimensional ℝ E] in
private theorem one_step (A : E →ₗ[ℝ] E) (h : Preserves Ω A) (x : E)
    (hn : Ω.pair (A x) x ≠ 0) : ∃ B, Corrects Ω A B ∧ B x = x := by
  refine ⟨(transvection Ω (x - A x) (Ω.pair (A x) x)⁻¹).comp A, ?_, ?_⟩
  · apply adjust Ω A h
    intro w hw
    have hw' := h w x
    rw [hw] at hw'
    rw [map_sub, hw', sub_self]
  · rw [LinearMap.comp_apply, transvection_apply, map_sub, diagonal, sub_zero,
      inv_mul_cancel₀ hn, one_smul, add_comm, sub_add_cancel]

private theorem correct_vector (A : E →ₗ[ℝ] E) (h : Preserves Ω A) (x : E) :
    ∃ B, Corrects Ω A B ∧ B x = x := by
  by_cases hx : A x = x
  · exact ⟨A, ⟨h, fun _ hw => hw, fun hw => hw⟩, hx⟩
  by_cases hn : Ω.pair (A x) x = 0
  · obtain ⟨z, h₁, h₂⟩ := common_witness Ω A h x hx
    let d := A z - z
    let B := (transvection Ω d 1).comp A
    have hb : Corrects Ω A B := by
      apply adjust Ω A h
      intro w hw
      have hw' := h w z
      rw [hw] at hw'
      exact (map_sub (Ω.pair w) (A z) z).trans (sub_eq_zero.mpr hw')
    have hpair : Ω.pair (B x) x ≠ 0 := by
      change Ω.pair (transvection Ω d 1 (A x)) x ≠ 0
      rw [transvection_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hn, zero_add, one_mul, Ω.skew d x]
      exact mul_ne_zero h₂ (neg_ne_zero.mpr h₁)
    obtain ⟨C, hc, hc'⟩ := one_step Ω B hb.1 x hpair
    exact ⟨C, ⟨hc.1, fun w hw => hc.2.1 w (hb.2.1 w hw),
      fun hC => hb.2.2 (hc.2.2 hC)⟩, hc'⟩
  · exact one_step Ω A h x hn

private theorem fix_list (A : E →ₗ[ℝ] E) (h : Preserves Ω A) (l : List E) :
    ∃ B : E →ₗ[ℝ] E, Preserves Ω B ∧ (∀ x ∈ l, B x = x) ∧ (Word Ω B → Word Ω A) := by
  induction l with
  | nil => exact ⟨A, h, by simp, fun hA => hA⟩
  | cons x l ih =>
    obtain ⟨B, hB, hfix, hw⟩ := ih
    obtain ⟨C, hc, hx⟩ := correct_vector Ω B hB x
    refine ⟨C, hc.1, ?_, fun hC => hw (hc.2.2 hC)⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hc.2.1 y (hfix y hy)

/-- Factorization into transvections. -/
theorem generated (A : E →ₗ[ℝ] E) (h : Preserves Ω A) : Word Ω A := by
  let b := Module.finBasis ℝ E
  obtain ⟨B, _, hfix, hw⟩ := fix_list Ω A h (List.ofFn fun i => b i)
  have hb : B = LinearMap.id := by
    apply b.ext
    intro i
    apply hfix
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  apply hw
  rw [hb]
  exact Word.empty

open scoped ContDiff

private theorem smooth_step (v : E) (c : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => transvection Ω v (p.1 * c) p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => Ω.pair p.2 v) :=
    (LinearMap.toContinuousLinearMap (Ω.pair.flip v)).contDiff.comp contDiff_snd
  exact contDiff_snd.add (((contDiff_fst.mul contDiff_const).mul hs).smul contDiff_const)

/-- The path extends to all real parameters. -/
theorem smooth_path (A : E →ₗ[ℝ] E) (h : Preserves Ω A) :
    ∃ P Q : ℝ → E →ₗ[ℝ] E,
      P 0 = LinearMap.id ∧ P 1 = A ∧ (∀ t, Preserves Ω (P t)) ∧
      (∀ t x, P t (Q t x) = x) ∧ (∀ t x, Q t (P t x) = x) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => P p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Q p.1 p.2) := by
  have hw := generated Ω A h
  clear h
  induction hw with
  | empty =>
    exact ⟨fun _ => LinearMap.id, fun _ => LinearMap.id, rfl, rfl,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, contDiff_snd, contDiff_snd⟩
  | @step A v c _ ih =>
    obtain ⟨P, Q, hp, ha, hs, hinv, hinv', hP, hQ⟩ := ih
    refine ⟨fun t => (transvection Ω v (t * c)).comp (P t),
      fun t => (Q t).comp (transvection Ω v (t * (-c))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      simp [transvection_apply, hp]
    · simp [ha]
    · intro t x y
      exact (preserves_transvection Ω v (t * c) (P t x) (P t y)).trans (hs t x y)
    · intro t x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hinv, mul_neg]
      simpa only [neg_neg] using inverse_transvection Ω v (-(t * c)) x
    · intro t x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_neg, inverse_transvection, hinv']
    · exact (smooth_step Ω v c).comp (contDiff_fst.prodMk hP)
    · exact hQ.comp (contDiff_fst.prodMk (smooth_step Ω v (-c)))

/-- The horizontal coordinate space. -/
abbrev Horizontal (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def standardPair (n : ℕ) : Horizontal n →ₗ[ℝ] Horizontal n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Horizontal n => ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i))
    (by
      intro u v w
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring)
    (by
      intro c u v
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring)
    (by
      intro u v w
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring)
    (by
      intro c u v
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring)

def standard (n : ℕ) : Form (Horizontal n) where
  pair := standardPair n
  skew := by
    intro x y
    simp only [standardPair, LinearMap.mk₂_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  separates := by
    intro x y he
    apply Prod.ext
    · funext i
      have h := DFunLike.congr_fun he (0, fun j => if i = j then (1 : ℝ) else 0)
      simpa [standardPair] using h
    · funext i
      have h := DFunLike.congr_fun he ((fun j => if i = j then (1 : ℝ) else 0), 0)
      simpa [standardPair] using h

theorem standard_apply {n : ℕ} (x y : Horizontal n) :
    (standard n).pair x y = ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i) := rfl

end ContNN.LinearPath
end
end

/-! # Paths.lean -/
section

/-!
# An exact path via contact dilations
We prove a stronger version of endpoint approximation. Smooth division
along the dilation parameter gives a smooth extension through zero.
In (x,y,z) coordinates linLift9 includes the quadratic change of z
coming from s = z − (x·y)/2.
-/
noncomputable section
open scoped ContDiff
namespace ContactNN
open Filter Topology
variable {ι : Type} [Fintype ι]

def hTrans (g : Phase ι) : MapE ι := fun x =>
  (x.1 + g.1, x.2.1 + g.2.1, x.2.2 + pairing g.2.1 x.1 + g.2.2)

def hInv (g : Phase ι) : Phase ι :=
  (-g.1, -g.2.1, pairing g.2.1 g.1 - g.2.2)
private theorem heis_dot_comm (a b : Vec ι) : pairing a b = pairing b a := by
  unfold pairing
  simp only [mul_comm]

private theorem heis_dot_add (a b c : Vec ι) : pairing a (b+c) = pairing a b + pairing a c := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

private theorem heis_add_dot (a b c : Vec ι) : pairing (a+b) c = pairing a c + pairing b c := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

private theorem heis_dot_neg (a b : Vec ι) : pairing a (-b) = -pairing a b := by
  simp [pairing,Finset.sum_neg_distrib]

private theorem heis_neg_dot (a b : Vec ι) : pairing (-a) b = -pairing a b := by
  simp [pairing,Finset.sum_neg_distrib]

theorem hTrans_inverse (g x : Phase ι) : hTrans (hInv g) (hTrans g x) = x ∧
    hTrans g (hTrans (hInv g) x) = x := by
  rcases x with ⟨q,p,z⟩
  simp only [hTrans,hInv,Prod.mk.injEq,heis_dot_add,heis_dot_neg,heis_neg_dot]
  simp [← add_assoc]
  ring_nf
  simp
theorem hTrans_contact (g : Phase ι) :
    Differentiable ℝ (hTrans g) ∧ ∀ x v, pull (hTrans g) x v = alpha x v := by
  have ht (x : Phase ι) := hasFDerivAt_id (𝕜 := ℝ) x
  constructor <;> intro x
  all_goals
    have h := ht x
    have hp := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
      ((hasFDerivAt_apply (𝕜 := ℝ) i x.1).comp x h.fst).const_mul (g.2.1 i))
    have H := (h.fst.add_const g.1).prodMk ((h.snd.fst.add_const g.2.1).prodMk
      ((h.snd.snd.fun_add hp).add_const g.2.2))
    change HasFDerivAt (hTrans g) _ x at H
  · exact H.differentiableAt
  · intro v
    unfold pull alpha
    rw [H.fderiv]
    simp only [hTrans,ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul]
    change v.2.2 + pairing g.2.1 v.1 - pairing (x.2.1 + g.2.1) v.1 = _
    rw [heis_add_dot]
    ring
def PathTo (s : Bool) (F : MapE ι) (θ : ℝ → MapE ι) : Prop :=
  ContDiff ℝ ∞ (fun y : ℝ × Phase ι => θ y.1 y.2) ∧ θ 0 = id ∧ θ 1 = F ∧
  ∀ t, Diffeo (θ t) ∧ Contact s (θ t)

end ContactNN
end
section
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {s : Bool} {F G : MapE ι}
set_option maxHeartbeats 1500000

theorem diffeo_comp7 (hg : Diffeo G) (hf : Diffeo F) : Diffeo (G ∘ F) := by
  obtain ⟨sf,f,dsf,lf,rf⟩ := hf
  obtain ⟨sg,g,dsg,lg,rg⟩ := hg
  exact ⟨sg.comp sf, f ∘ g, dsf.comp dsg,
    fun x => by simp only [Function.comp_apply,lg _,lf _],
    fun x => by simp only [Function.comp_apply,rf _,rg _]⟩

theorem good_comp7 (hg : Diffeo G ∧ Contact s G) (hf : Diffeo F ∧ Contact s F) :
    Diffeo (G ∘ F) ∧ Contact s (G ∘ F) :=
  ⟨diffeo_comp7 hg.1 hf.1,contact_comp (hg.1.1.differentiable (by simp))
    (hf.1.1.differentiable (by simp)) hg.2 hf.2⟩

private theorem trans_smooth7 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → Phase ι} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => hTrans (u x) (v x)) := by
  have b : ContDiff ℝ ∞ (fun x => pairing (u x).2.1 (v x).1) :=
    ContDiff.sum fun i _ => (contDiff_pi.mp hu.snd.fst i).mul (contDiff_pi.mp hv.fst i)
  exact (hv.fst.add hu.fst).prodMk ((hv.snd.fst.add hu.snd.fst).prodMk
      ((hv.snd.snd.add b).add hu.snd.snd))

theorem trans_diffeo7 (g : Phase ι) (s : Bool) : Diffeo (hTrans g) ∧ Contact s (hTrans g) := by
  have sm (v : Phase ι) : ContDiff ℝ ∞ (hTrans v) :=
    trans_smooth7 (u := fun _ => v) (v := id) contDiff_const contDiff_id
  refine ⟨⟨sm _,hTrans (hInv g),sm _,fun x => (hTrans_inverse g x).1,
    fun x => (hTrans_inverse g x).2⟩,fun x => ⟨1,one_pos,fun _ => rfl,?_⟩⟩
  intro v
  rw [(hTrans_contact _).2,one_mul]

theorem L41 (hf : Diffeo F) (hc : Contact s F)
    (h : ∀ B : MapE ι, Diffeo B → Contact s B → B 0 = 0 → ∃ θ, PathTo s B θ) :
    ∃ θ, PathTo s F θ := by
  let g := F 0
  let B := hTrans (hInv g) ∘ F
  have bo : B 0 = 0 := by
    have t : hTrans g 0 = g := by simp [hTrans,pairing]
    change hTrans (hInv g) g = 0
    simpa only [t] using (hTrans_inverse g 0).1
  have hb := good_comp7 (trans_diffeo7 (hInv g) s) ⟨hf,hc⟩
  obtain ⟨θ,sθ,z,o,d⟩ := h B hb.1 hb.2 bo
  refine ⟨fun t => hTrans (t • g) ∘ θ t,?_,?_,?_,fun t => good_comp7 (trans_diffeo7 _ s) (d t)⟩
  · exact trans_smooth7 (u := fun y : ℝ × Phase ι => y.1 • g)
      (v := fun y => θ y.1 y.2) (contDiff_fst.smul contDiff_const) sθ
  · funext x
    simp [z,hTrans,pairing]
  · funext x
    simp only [o,one_smul,Function.comp_apply,B]
    exact (hTrans_inverse g _).2

def dil7 (t : ℝ) : MapE ι := fun x => (t • x.1,t • x.2.1,t^2 * x.2.2)

private theorem dil_smooth7 (t : ℝ) : ContDiff ℝ ∞ (dil7 (ι := ι) t) := by
  have h : ContDiff ℝ ∞ (id : MapE ι) := contDiff_id
  exact (contDiff_const.smul h.fst).prodMk ((contDiff_const.smul h.snd.fst).prodMk
    (contDiff_const.mul h.snd.snd))

theorem dil_diffeo7 (t : ℝ) (ht : t ≠ 0) : Diffeo (dil7 (ι := ι) t) := by
  refine ⟨dil_smooth7 _,dil7 t⁻¹,dil_smooth7 _,?_,?_⟩
  · intro x
    simp [dil7,smul_smul,ht]
  · intro x
    simp [dil7,smul_smul,ht]

theorem dil_pull7 (t : ℝ) (x v : Phase ι) : pull (dil7 t) x v = t^2 * alpha x v := by
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := (h.fst.const_smul t).prodMk ((h.snd.fst.const_smul t).prodMk
    (h.snd.snd.const_mul (t^2)))
  change HasFDerivAt (dil7 t) _ x at hd
  unfold pull alpha
  rw [hd.fderiv]
  simp only [dil7, ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,pairing,
    Pi.smul_apply,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change t * x.2.1 i * (t * v.1 i) = t ^ 2 * (x.2.1 i * v.1 i)
  ring

theorem dil_conjugate7 (hf : Diffeo F) (hc : Contact s F) {t : ℝ} (ht : t ≠ 0) :
    let B := dil7 t⁻¹ ∘ F ∘ dil7 t
    Diffeo B ∧ Contact s B := by
  let G := F ∘ dil7 t
  have hg : Diffeo G := diffeo_comp7 hf (dil_diffeo7 t ht)
  refine ⟨diffeo_comp7 (dil_diffeo7 t⁻¹ (inv_ne_zero ht)) hg,?_⟩
  intro x
  obtain ⟨a,ha,hs,e⟩ := hc (dil7 t x)
  refine ⟨a,ha,hs,fun v => ?_⟩
  change pull (dil7 t⁻¹ ∘ G) x v = _
  unfold pull
  rw [fderiv_comp x ((dil_smooth7 t⁻¹).differentiable (by simp) _)
    (hg.1.differentiable (by simp) _)]
  change pull (dil7 t⁻¹) (G x) (fderiv ℝ G x v) = _
  rw [dil_pull7]
  unfold G
  rw [fderiv_comp x (hf.1.differentiable (by simp) _)
    ((dil_smooth7 t).differentiable (by simp) _)]
  change _ * pull F (dil7 t x) (fderiv ℝ (dil7 t) x v) = _
  rw [e]
  change _ * (a * pull (dil7 t) x v) = _
  rw [dil_pull7,mul_left_comm,←mul_assoc (t⁻¹ ^ 2),←mul_pow,inv_mul_cancel₀ ht,one_pow,one_mul]

/-- Local smooth extension of the dilated maps, plus the linear lifting data.
No path from the identity to the original map occurs here. -/
def AlexanderData (ι : Type) [Fintype ι] (s : Bool) : Prop :=
  ∀ B : MapE ι, Diffeo B → Contact s B → B 0 = 0 →
    ∃ A P : ℝ → MapE ι,
      (∀ t : ℝ, t ≠ 0 → A t = dil7 t⁻¹ ∘ B ∘ dil7 t) ∧
      (∀ R : ℝ, 0 < R → ContDiffOn ℝ ∞ (fun y : ℝ × Phase ι => A y.1 y.2)
        {y | ‖y.2‖ < R}) ∧
      ContDiff ℝ ∞ (fun y : ℝ × Phase ι => P y.1 y.2) ∧
      A 0 ∘ P 0 = id ∧ P 1 = id ∧ ∀ t, Diffeo (P t) ∧ Contact s (P t)

theorem path_of_data9 (d : AlexanderData ι s) (hf : Diffeo F) (hc : Contact s F) :
    ∃ θ, PathTo s F θ := by
  apply L41 hf hc
  intro B db cb z
  obtain ⟨A,P,formula,localA,sp,h0,h1,good⟩ := d B db cb z
  have sa : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => A y.1 y.2) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have h : {u : ℝ × Phase ι | ‖u.2‖ < ‖y.2‖ + 1} ∈ 𝓝 y :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simp)
    exact (localA _ (by positivity)).contDiffAt h
  refine ⟨fun t => A t ∘ P t, sa.comp (contDiff_fst.prodMk sp), h0, ?_, ?_⟩
  · funext x
    simp [h1,formula 1 one_ne_zero,dil7]
  · intro t
    change Diffeo (A t ∘ P t) ∧ Contact s (A t ∘ P t)
    by_cases ht : t = 0
    · rw [ht,h0]
      exact ⟨⟨contDiff_id,id,contDiff_id,fun _ => rfl,fun _ => rfl⟩,
        fun x => ⟨1,one_pos,fun _ => rfl,fun v => by simp [pull]⟩⟩
    · rw [formula _ ht]
      exact good_comp7 (dil_conjugate7 db cb ht) (good t)

end ContactNN
end
end

/-! ## From smooth contact diffeomorphisms to isotopies, and sharp regularity -/

noncomputable section
namespace ContactNN
open scoped ContDiff
abbrev Horiz9 (ι : Type) := Vec ι × Vec ι
abbrev Mat9 (ι : Type) [Fintype ι] := Horiz9 ι →L[ℝ] Horiz9 ι
variable {ι : Type} [Fintype ι]
def hor9 (x : Phase ι) : Horiz9 ι := (x.1,x.2.1)
def ins9 (u : Horiz9 ι) : Phase ι := (u.1,u.2,0)
def omega9 (v w : Horiz9 ι) : ℝ := pairing v.1 w.2 - pairing w.1 v.2
def SympScale9 (M : Mat9 ι) (a : ℝ) : Prop :=
  ∀ v w, omega9 (M v) (M w) = a * omega9 v w
def linLift9 (M : Mat9 ι) (a : ℝ) : MapE ι := fun x =>
  let u := hor9 x
  ( (M u).1, (M u).2, a * x.2.2 + (pairing (M u).2 (M u).1 - a * pairing u.2 u.1)/2 )
end ContactNN
end

noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι]
def SPPath9 (M : Mat9 ι) : Prop :=
  ∃ N : ℝ → Mat9 ι, ContDiff ℝ ∞ N ∧ N 0 = ContinuousLinearMap.id ℝ _ ∧
    N 1 = M ∧ ∀ t, SympScale9 (N t) 1

def Acts9 (M : Mat9 ι) (W : Set (Horiz9 ι)) : Prop := ∀ w ∈ W, M w = w

variable [DecidableEq ι]
def e9 (i : ι) : Horiz9 ι := (Pi.single i 1,0)
def f9 (i : ι) : Horiz9 ι := (0,Pi.single i 1)

def PlaneSet9 (J : Finset ι) : Set (Horiz9 ι) := {w | ∃ i ∈ J, w = e9 i ∨ w = f9 i}
end ContactNN
end

/-! Contact lifts of conformally symplectic linear maps. -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] {M : Mat9 ι} {a : ℝ}

private theorem lin_pair_deriv9 {u w : Phase ι → Vec ι} {U W : Phase ι →L[ℝ] Vec ι}
    {x : Phase ι} (hu : HasFDerivAt u U x) (hw : HasFDerivAt w W x) :
    ∃ D : Phase ι →L[ℝ] ℝ, HasFDerivAt (fun y => pairing (u y) (w y)) D x ∧
    ∀ v, D v = pairing (U v) (w x) + pairing (u x) (W v) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) i (u x)).comp x hu).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) i (w x)).comp x hw))
  refine ⟨_, h, ?_⟩
  intro v
  simp only [pairing, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm, mul_comm (w x i)]

private theorem lin_pair_swap9 (v w : Vec ι) : pairing v w = pairing w v := by
  simp [pairing,mul_comm]

set_option maxHeartbeats 1200000 in
theorem linLift9_pull (h : SympScale9 M a) (x v : Phase ι) :
    pull (linLift9 M a) x v = a * alpha x v := by
  have d := hasFDerivAt_id (𝕜 := ℝ) x
  have du := d.fst.prodMk d.snd.fst
  have dm := M.hasFDerivAt.comp x du
  obtain ⟨P,hp,ep⟩ := lin_pair_deriv9 dm.snd dm.fst
  obtain ⟨Q,hq,eq⟩ := lin_pair_deriv9 d.snd.fst d.fst
  have dz := (d.snd.snd.const_mul a).fun_add ((hp.fun_sub (hq.const_mul a)).const_mul (2:ℝ)⁻¹)
  have de := dm.fst.prodMk (dm.snd.prodMk dz)
  have ee : linLift9 M a = (fun y => ((M (hor9 y)).1, (M (hor9 y)).2,
      a * y.2.2 + (2:ℝ)⁻¹ * (pairing (M (hor9 y)).2 (M (hor9 y)).1
        - a * pairing (hor9 y).2 (hor9 y).1))) := by
    funext y
    simp [linLift9,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y => ((M (hor9 y)).1, (M (hor9 y)).2,
      a * y.2.2 + (2:ℝ)⁻¹ * (pairing (M (hor9 y)).2 (M (hor9 y)).1
        - a * pairing (hor9 y).2 (hor9 y).1))) _ x at de
  rw [ee]
  unfold pull alpha
  rw [de.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ep,eq,smul_eq_mul]
  change a * v.2.2 + (2:ℝ)⁻¹ * ((pairing (M (hor9 v)).2 (M (hor9 x)).1 +
    pairing (M (hor9 x)).2 (M (hor9 v)).1) -
    a * (pairing v.2.1 x.1 + pairing x.2.1 v.1)) -
    pairing (M (hor9 x)).2 (M (hor9 v)).1 = a * (v.2.2 - pairing x.2.1 v.1)
  have hs := h (hor9 x) (hor9 v)
  unfold omega9 at hs
  rw [lin_pair_swap9 (M (hor9 x)).1,lin_pair_swap9 (M (hor9 v)).1,
    lin_pair_swap9 (hor9 x).1,lin_pair_swap9 (hor9 v).1] at hs
  change pairing (M (hor9 v)).2 (M (hor9 x)).1 - pairing (M (hor9 x)).2 (M (hor9 v)).1 =
    a * (pairing v.2.1 x.1 - pairing x.2.1 v.1) at hs
  linarith only [hs]

private theorem lin_pair_smooth9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → Vec ι} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun y => pairing (u y) (w y)) :=
  ContDiff.sum (fun i _ => (contDiff_pi.mp hu i).mul (contDiff_pi.mp hw i))

theorem linLift9_smooth {N : ℝ → Mat9 ι} {b : ℝ → ℝ} (hN : ContDiff ℝ ∞ N)
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y : ℝ × Phase ι => linLift9 (N y.1) (b y.1) y.2) := by
  have hx : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => y.2) := contDiff_snd
  have hu : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => hor9 y.2) := hx.fst.prodMk hx.snd.fst
  have hm := (hN.comp contDiff_fst).clm_apply hu
  have ha : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => b y.1) := hb.comp contDiff_fst
  exact hm.fst.prodMk (hm.snd.prodMk ((ha.mul hx.snd.snd).add
    (((lin_pair_smooth9 hm.snd hm.fst).sub (ha.mul (lin_pair_smooth9 hu.snd hu.fst))).div_const 2)))

theorem linLift9_fixed (M : Mat9 ι) (a : ℝ) : ContDiff ℝ ∞ (linLift9 M a) :=
  (linLift9_smooth (contDiff_const (c := M)) (contDiff_const (c := a))).comp
    ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)

theorem linLift9_comp {N : Mat9 ι} {b : ℝ}
    (h : Function.LeftInverse N M) (he : b * a = 1) (x : Phase ι) :
    linLift9 N b (linLift9 M a x) = x := by
  have hy : hor9 (linLift9 M a x) = M (hor9 x) := rfl
  unfold linLift9 at *
  simp only [hy,h (hor9 x)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change b * (a * x.2.2 + (pairing (M (hor9 x)).2 (M (hor9 x)).1 -
    a * pairing (hor9 x).2 (hor9 x).1) / 2) + (pairing (hor9 x).2 (hor9 x).1 -
    b * pairing (M (hor9 x)).2 (M (hor9 x)).1) / 2 = x.2.2
  rw [mul_add,← mul_assoc,he,one_mul,mul_div_assoc',mul_sub,← mul_assoc,he,one_mul]
  ring

theorem linLift9_diffeo (hm : Function.Bijective M) (ha : 0 < a) :
    Diffeo (linLift9 M a) := by
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hm.1)
    (LinearMap.range_eq_top.mpr hm.2)
  let N := e.symm.toContinuousLinearMap
  exact ⟨linLift9_fixed M a, linLift9 N a⁻¹, linLift9_fixed N a⁻¹,
    linLift9_comp (fun x => e.symm_apply_apply x) (inv_mul_cancel₀ ha.ne'),
    linLift9_comp (fun x => e.apply_symm_apply x) (mul_inv_cancel₀ ha.ne')⟩

end ContactNN
end

/-! ## A constant contact multiplier gives a symplectic multiplier on the base -/
section
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] {ψ : MapE ι}
set_option maxHeartbeats 1000000

private theorem scale_pair9 {u w : Phase ι → Vec ι} {U W : Phase ι →L[ℝ] Vec ι}
    {x : Phase ι} (hu : HasFDerivAt u U x) (hw : HasFDerivAt w W x) :
    ∃ D : Phase ι →L[ℝ] ℝ, HasFDerivAt (fun y => pairing (u y) (w y)) D x ∧
    ∀ v, D v = pairing (U v) (w x) + pairing (u x) (W v) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : ι) _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) i (u x)).comp x hu).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) i (w x)).comp x hw))
  refine ⟨_, h, ?_⟩
  intro v
  simp only [pairing, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm, mul_comm (w x i)]

private theorem scale_Dpull9 {a : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : ∀ x v, pull ψ x v = a * alpha x v)
    (x v w : Phase ι) :
    alpha (ψ x) (fderiv ℝ (fderiv ℝ ψ) x v w)
      - pairing (fderiv ℝ ψ x v).2.1 (fderiv ℝ ψ x w).1 = -(a * pairing v.2.1 w.1) := by
  have df' : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have d := (hψ.differentiable (by simp) x).hasFDerivAt
  have h := (df'.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  obtain ⟨P,hp,hp'⟩ := scale_pair9 d.snd.fst h.fst
  obtain ⟨Q,hq,hq'⟩ := scale_pair9 (hasFDerivAt_id (𝕜 := ℝ) x).snd.fst
    (hasFDerivAt_const w.1 x)
  have hA := h.snd.snd.fun_sub hp
  have hB := (hasFDerivAt_const w.2.2 x (𝕜 := ℝ)).fun_sub hq
  change HasFDerivAt (fun y => pull ψ y w) _ x at hA
  rw [show (fun y => pull ψ y w) = (fun y => a * alpha y w) from funext (fun y => hs y w)] at hA
  have e := congrArg (fun L : Phase ι →L[ℝ] ℝ => L v) (hA.unique (hB.const_mul a))
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hp',hq'] at e
  have b : ((fderiv ℝ ψ x).comp (0 : Phase ι →L[ℝ] Phase ι) +
      (fderiv ℝ (fderiv ℝ ψ) x).flip w) v = fderiv ℝ (fderiv ℝ ψ) x v w := by simp
  change (_ : ℝ) = _ at e
  let B := (fderiv ℝ ψ x).comp (0 : Phase ι →L[ℝ] Phase ι) +
      (fderiv ℝ (fderiv ℝ ψ) x).flip w
  change (B v).2.2 - (pairing (fderiv ℝ ψ x v).2.1 (fderiv ℝ ψ x w).1 +
      pairing (ψ x).2.1 (B v).1) = a * (0 - (pairing v.2.1 w.1 + pairing x.2.1 0)) at e
  have bt : B v = fderiv ℝ (fderiv ℝ ψ) x v w := b
  rw [bt,show pairing x.2.1 0 = 0 by simp [pairing]] at e
  unfold alpha
  linarith only [e]

theorem scale_dalpha9 {a : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : ∀ x v, pull ψ x v = a * alpha x v)
    (x v w : Phase ι) : dalpha (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = a * dalpha v w := by
  have sym : IsSymmSndFDerivAt ℝ ψ x :=
    hψ.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hv := scale_Dpull9 hψ hs x v w
  have hw := scale_Dpull9 hψ hs x w v
  rw [sym w v] at hw
  have eq (u z : Phase ι) : dalpha u z = pairing z.2.1 u.1 - pairing u.2.1 z.1 :=
    by simp [dalpha,pairing,mul_comm]
  rw [eq,eq]
  linarith only [hv,hw]

theorem sympScale_of_pull9 {F : MapE ι} {a : ℝ} {M : Mat9 ι}
    (hf : ContDiff ℝ ∞ F) (hp : ∀ x v, pull F x v = a * alpha x v)
    (hm : ∀ x, hor9 (F x) = M (hor9 x)) : SympScale9 M a := by
  have df := (hf.differentiable (by simp) 0).hasFDerivAt
  have di := hasFDerivAt_id (𝕜 := ℝ) (0 : Phase ι)
  have d₁ := df.fst.prodMk df.snd.fst
  have d₂ := M.hasFDerivAt.comp (0 : Phase ι) (di.fst.prodMk di.snd.fst)
  change HasFDerivAt (fun x => hor9 (F x)) _ (0 : Phase ι) at d₁
  rw [show (fun x => hor9 (F x)) = M ∘ hor9 from funext hm] at d₁
  have d (u : Horiz9 ι) : hor9 (fderiv ℝ F 0 (ins9 u)) = M u :=
    congrArg (fun L : Phase ι →L[ℝ] Horiz9 ι => L (ins9 u)) (d₁.unique d₂)
  intro v w
  rw [← d v, ← d w]
  exact scale_dalpha9 hf hp 0 (ins9 v) (ins9 w)

theorem injective_of_sympScale9 {a : ℝ} {M : Mat9 ι} (ha : 0 < a)
    (hm : SympScale9 M a) : Function.Injective M := by
  intro u v h
  have hω (w : Horiz9 ι) : omega9 u w = omega9 v w := by
    apply mul_left_cancel₀ ha.ne'
    rw [← hm, ← hm, h]
  have h' : ins9 u = ins9 v :=
    contact_ext 0 _ _ (by simp [alpha, ins9, pairing]) (fun w => hω (hor9 w))
  exact congrArg hor9 h'

theorem bijective_of_sympScale9 {a : ℝ} {M : Mat9 ι} (ha : 0 < a)
    (hm : SympScale9 M a) : Function.Bijective M := by
  have hi : Function.Injective M.toLinearMap := injective_of_sympScale9 ha hm
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

end ContactNN
end
end

noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι]

theorem sp_id9 (ι : Type) [Fintype ι] : SPPath9 (ContinuousLinearMap.id ℝ (Horiz9 ι)) := by
  refine ⟨fun _ => ContinuousLinearMap.id ℝ _,contDiff_const,rfl,rfl,fun _ v w => ?_⟩
  simp

theorem sp_end9 {M : Mat9 ι} (hM : SPPath9 M) : SympScale9 M 1 := by
  obtain ⟨N,_,_,rfl,h⟩ := hM
  exact h 1

theorem sp_comp9 {M N : Mat9 ι} (hM : SPPath9 M) (hN : SPPath9 N) : SPPath9 (M.comp N) := by
  obtain ⟨F,hF,f0,rfl,sF⟩ := hM
  obtain ⟨G,hG,g0,rfl,sG⟩ := hN
  refine ⟨fun t => (F t).comp (G t),hF.clm_comp hG,?_,rfl,fun t v w => ?_⟩
  · simp [f0,g0]
  · simp [sF t (G t v) (G t w),sG t v w]

/-- The linear functional associated with the first vector of the standard form. -/
def trsForm9 (x : Horiz9 ι) : Horiz9 ι →L[ℝ] ℝ :=
  let q := ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)
  let p := ContinuousLinearMap.snd ℝ (Vec ι) (Vec ι)
  let coord : ι → Vec ι →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  (∑ i, x.1 i • ((coord i).comp p)) - ∑ i, x.2 i • ((coord i).comp q)

theorem trsForm9_apply (x y : Horiz9 ι) : trsForm9 x y = omega9 x y := by
  simp [trsForm9, omega9, pairing, mul_comm]

theorem trs_swap9 (x y : Horiz9 ι) : omega9 x y = -omega9 y x := by
  simp [omega9]

theorem trs_self9 (x : Horiz9 ι) : omega9 x x = 0 := sub_self _

theorem trs_addR9 (x y z : Horiz9 ι) :
    omega9 x (y + z) = omega9 x y + omega9 x z := by
  rw [← trsForm9_apply, map_add, trsForm9_apply, trsForm9_apply]

theorem trs_addL9 (x y z : Horiz9 ι) :
    omega9 (x + y) z = omega9 x z + omega9 y z := by
  rw [trs_swap9, trs_addR9, trs_swap9 z x, trs_swap9 z y]
  ring

theorem trs_smulR9 (x y : Horiz9 ι) (a : ℝ) :
    omega9 x (a • y) = a * omega9 x y := by
  rw [← trsForm9_apply, map_smul, trsForm9_apply, smul_eq_mul]

theorem trs_smulL9 (x y : Horiz9 ι) (a : ℝ) :
    omega9 (a • x) y = a * omega9 x y := by
  rw [trs_swap9, trs_smulR9, trs_swap9 y x]
  ring

theorem trs_subL9 (x y z : Horiz9 ι) :
    omega9 (x - y) z = omega9 x z - omega9 y z := by
  rw [trs_swap9, ← trsForm9_apply, map_sub, trsForm9_apply, trsForm9_apply,
    trs_swap9 z x, trs_swap9 z y]
  ring

/-- A transvection joined to the identity by scaling its rank-one correction. -/
def trsMap9 (u : Horiz9 ι) (a : ℝ) : Mat9 ι :=
  ContinuousLinearMap.id ℝ _ + a • (trsForm9 u).smulRight u

theorem trsMap9_apply (u : Horiz9 ι) (a : ℝ) (v : Horiz9 ι) :
    trsMap9 u a v = v + (a * omega9 u v) • u := by
  simp [trsMap9, trsForm9_apply, smul_smul]

theorem trsPath9 (u : Horiz9 ι) (a : ℝ) : SPPath9 (trsMap9 u a) := by
  refine ⟨fun t => trsMap9 u (t*a), ?_, ?_, ?_, fun t v w => ?_⟩
  · exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  · simp [trsMap9]
  · simp
  · rw [trsMap9_apply, trsMap9_apply, trs_addL9, trs_addR9, trs_addR9,
      trs_smulR9, trs_smulL9, trs_smulR9, trs_smulL9, trs_self9, trs_swap9 v u]
    ring

theorem trans_move9 {x y : Horiz9 ι} {W : Set (Horiz9 ι)} (h : omega9 y x ≠ 0)
    (hW : ∀ w ∈ W, omega9 y w = omega9 x w) :
    ∃ N : Mat9 ι, SPPath9 N ∧ Acts9 N W ∧ N x = y := by
  refine ⟨trsMap9 (y-x) (omega9 y x)⁻¹, trsPath9 _ _, fun w hw => ?_, ?_⟩
  · simp [trsMap9_apply, trs_subL9, hW w hw]
  · simp [trsMap9_apply, trs_subL9, trs_self9, h]

end ContactNN
end

/-! ## Reducing a symplectic map by successive symplectic pairs -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A symplectic map fixing each standard basis vector is the identity.
The two types of coordinates are recovered by pairing with the opposite vector. -/
private theorem spi_ext9 {L : Mat9 ι} (hL : SympScale9 L 1)
    (h : Acts9 L (PlaneSet9 Finset.univ)) :
    L = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · funext i
    have d := hL x (f9 i)
    rw [h (f9 i) ⟨i, Finset.mem_univ i, Or.inr rfl⟩] at d
    simpa [omega9, f9, pairing, Pi.single_apply, mul_ite] using d
  · funext i
    have d := hL (e9 i) x
    rw [h (e9 i) ⟨i, Finset.mem_univ i, Or.inl rfl⟩] at d
    simpa [omega9, e9, pairing, Pi.single_apply] using d

/-- Successively correct the images of standard pairs by symplectic paths.
At the end K M = I, so reversing the path to K and composing on the right
by M gives a smooth path from the identity to M. -/
theorem sp_all9
    (step : ∀ {J : Finset ι} {i : ι} {M : Mat9 ι}, i ∉ J → SympScale9 M 1 →
      Acts9 M (PlaneSet9 J) →
      ∃ N : Mat9 ι, SPPath9 N ∧ Acts9 (N.comp M) (PlaneSet9 (insert i J)))
    (comp : ∀ {M N : Mat9 ι}, SPPath9 M → SPPath9 N → SPPath9 (M.comp N))
    (spid : SPPath9 (ContinuousLinearMap.id ℝ (Horiz9 ι)))
    {M : Mat9 ι} (hm : SympScale9 M 1) : SPPath9 M := by
  have sym {K : Mat9 ι} (hk : SPPath9 K) : SympScale9 (K.comp M) 1 := by
    obtain ⟨F, _, _, rfl, hF⟩ := hk
    intro v w
    simp only [ContinuousLinearMap.comp_apply, hF 1 (M v) (M w), hm v w, one_mul]
  have aux (J : Finset ι) : ∃ K : Mat9 ι, SPPath9 K ∧ Acts9 (K.comp M) (PlaneSet9 J) := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨_, spid, ?_⟩
      simp [Acts9, PlaneSet9]
    | @insert i J hi ih =>
      obtain ⟨K, hk, fixK⟩ := ih
      obtain ⟨N, hn, fixN⟩ := step hi (sym hk) fixK
      exact ⟨_, comp hn hk, fixN⟩
  obtain ⟨K, hk, fixK⟩ := aux Finset.univ
  have inv := spi_ext9 (sym hk) fixK
  obtain ⟨F, hF, f0, f1, sF⟩ := hk
  refine ⟨fun t => (F (1-t)).comp M, ?_, ?_, ?_, fun t v w => ?_⟩
  · exact (hF.comp (contDiff_const.sub contDiff_id)).clm_comp contDiff_const
  · simpa only [sub_zero, f1] using inv
  · simp [f0]
  · simp only [ContinuousLinearMap.comp_apply, sF (1-t) (M v) (M w), hm v w, one_mul]

end ContactNN
end

/-! ## Reduction by symplectic basis pairs -/
section
noncomputable section
namespace ContactNN
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 900000

private theorem ps_fixed {M : Mat9 ι} {W : Set (Horiz9 ι)} (hm : SympScale9 M 1)
    (fix : Acts9 M W) (v : Horiz9 ι) {w : Horiz9 ι} (hw : w ∈ W) :
    omega9 (M v) w = omega9 v w := by
  simpa only [fix w hw, one_mul] using hm v w

variable [DecidableEq ι] {J : Finset ι} {i : ι} {M : Mat9 ι}

private theorem ps_standard (i : ι) :
    omega9 (e9 i) (f9 i) = 1 ∧ omega9 (f9 i) (e9 i) = -1 ∧
    omega9 (e9 i) (e9 i) = 0 ∧ omega9 (f9 i) (f9 i) = 0 := by
  simp [e9, f9, omega9, pairing, Pi.single_apply]

private theorem ps_old (hi : i ∉ J) {w : Horiz9 ι} (hw : w ∈ PlaneSet9 J) :
    omega9 (e9 i) w = 0 ∧ omega9 (f9 i) w = 0 := by
  obtain ⟨j, hj, h⟩ := hw
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  rcases h with rfl | rfl <;>
    simp [e9, f9, omega9, pairing, Pi.single_apply, ne, ne.symm]

omit [DecidableEq ι] in
private theorem ps_via {x z y : Horiz9 ι} {W : Set (Horiz9 ι)}
    (h₁ : omega9 z x ≠ 0) (h₂ : omega9 y z ≠ 0)
    (hW : ∀ w ∈ W, omega9 z w = omega9 x w ∧ omega9 y w = omega9 z w) :
    ∃ N : Mat9 ι, SPPath9 N ∧ Acts9 N W ∧ N x = y := by
  obtain ⟨A, hA, a, eA⟩ := trans_move9 (W := W) h₁ (fun w hw => (hW w hw).1)
  obtain ⟨B, hB, b, eB⟩ := trans_move9 (W := W) h₂ (fun w hw => (hW w hw).2)
  refine ⟨B.comp A, sp_comp9 hB hA, ?_, ?_⟩
  · intro w hw
    simp only [ContinuousLinearMap.comp_apply, a w hw, b w hw]
  · simp only [ContinuousLinearMap.comp_apply, eA, eB]

/-- Send the first vector to its prescribed image through an auxiliary vector.
Of the second vector, its image, and their sum, at least one pairs
nontrivially with both the source and target. All are orthogonal to the old pairs. -/
private theorem ps_first (hi : i ∉ J) (hm : SympScale9 M 1) (fix : Acts9 M (PlaneSet9 J)) :
    ∃ A : Mat9 ι, SPPath9 A ∧ Acts9 A (PlaneSet9 J) ∧ A (M (e9 i)) = e9 i := by
  obtain ⟨ef, fe, _, _⟩ := ps_standard i
  have mf : omega9 (M (f9 i)) (M (e9 i)) = -1 := by rw [hm, fe, one_mul]
  have hz : ∃ z : Horiz9 ι, omega9 z (M (e9 i)) ≠ 0 ∧ omega9 (e9 i) z ≠ 0 ∧
      ∀ w ∈ PlaneSet9 J, omega9 z w = 0 := by
    by_cases h : omega9 (f9 i) (M (e9 i)) = 0
    · by_cases k : omega9 (e9 i) (M (f9 i)) = 0
      · refine ⟨f9 i + M (f9 i), ?_, ?_, ?_⟩
        · simp [trs_addL9, h, mf]
        · simp [trs_addR9, k, ef]
        · intro w hw
          rw [trs_addL9, ps_fixed hm fix _ hw, (ps_old hi hw).2, add_zero]
      · refine ⟨M (f9 i), by simp [mf], k, ?_⟩
        intro w hw
        rw [ps_fixed hm fix _ hw, (ps_old hi hw).2]
    · exact ⟨f9 i, h, by simp [ef], fun w hw => (ps_old hi hw).2⟩
  obtain ⟨z, h₁, h₂, h₃⟩ := hz
  apply ps_via h₁ h₂
  intro w hw
  simp only [h₃ w hw, ps_fixed hm fix _ hw, (ps_old hi hw).1, and_self]

/-- Restore the second vector while fixing the first. If a single transvection
does not apply, the sum of the two standard vectors is a valid intermediate point. -/
private theorem ps_second (hi : i ∉ J) (hm : SympScale9 M 1) (fix : Acts9 M (PlaneSet9 J))
    (he : M (e9 i) = e9 i) :
    ∃ B : Mat9 ι, SPPath9 B ∧ Acts9 B (insert (e9 i) (PlaneSet9 J)) ∧ B (M (f9 i)) = f9 i := by
  let W := insert (e9 i) (PlaneSet9 J)
  have acts : Acts9 M W := by
    intro w hw
    rcases (Set.mem_insert_iff.mp hw) with rfl | hw
    · exact he
    · exact fix w hw
  by_cases h : omega9 (f9 i) (M (f9 i)) = 0
  · obtain ⟨ef, fe, ee, ff⟩ := ps_standard i
    have k : omega9 (e9 i) (M (f9 i)) = 1 := by
      simpa only [he, ef, one_mul] using hm (e9 i) (f9 i)
    apply ps_via (z := f9 i + e9 i)
    · simp [trs_addL9, h, k]
    · simp [trs_addR9, ff, fe]
    · intro w hw
      have h0 : omega9 (e9 i) w = 0 := by
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact ee
        · exact (ps_old hi hw).1
      simp only [trs_addL9, h0, add_zero, ps_fixed hm acts _ hw, and_self]
  · exact trans_move9 h (fun w hw => (ps_fixed hm acts _ hw).symm)

theorem pair_step9 (hi : i ∉ J) (hm : SympScale9 M 1) (fix : Acts9 M (PlaneSet9 J)) :
    ∃ N : Mat9 ι, SPPath9 N ∧ Acts9 (N.comp M) (PlaneSet9 (insert i J)) := by
  obtain ⟨A, hA, a, he⟩ := ps_first hi hm fix
  have ha : SympScale9 (A.comp M) 1 := by
    intro v w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sp_end9 hA, hm, one_mul]
  have fa : Acts9 (A.comp M) (PlaneSet9 J) := by
    intro w hw
    rw [ContinuousLinearMap.comp_apply, fix w hw, a w hw]
  obtain ⟨B, hB, b, hf⟩ := ps_second hi ha fa he
  refine ⟨B.comp A, sp_comp9 hB hA, ?_⟩
  rintro w ⟨j, hj, hw⟩
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rcases hw with rfl | rfl
    · exact (congrArg B he).trans (b _ (Set.mem_insert _ _))
    · exact hf
  · have old : w ∈ PlaneSet9 J := ⟨j, hj, hw⟩
    exact (congrArg B (fa w old)).trans (b _ (Set.mem_insert_of_mem _ old))

end ContactNN
end
end

noncomputable section
namespace ContactNN
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Interval
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate a smooth family of integrands over a compact interval.
On a closed parameter ball, the joint derivative has a constant majorant. -/
private theorem int_derivative9 (F : E × ℝ → V) (hF : ContDiff ℝ ∞ F) :
    ∃ G : E × ℝ → (E →L[ℝ] V), ContDiff ℝ ∞ G ∧ ∀ x : E,
      HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, F (y,s)) (∫ s in (0:ℝ)..1, G (x,s)) x := by
  letI := FiniteDimensional.proper ℝ E
  let G := fun z : E × ℝ => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_infty_iff_fderiv.mp hF).2.clm_comp contDiff_const
  have hFc (x : E) : Continuous (fun s => F (x,s)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hGc (x : E) : Continuous (fun s => G (x,s)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hd (x : E) : HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, F (y,s))
      (∫ s in (0:ℝ)..1, G (x,s)) x := by
    obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
      (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
        hG.continuous.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y s => F (y,s)) (F' := fun y s => G (y,s))
      (bound := fun _ => C) zero_lt_one
      (.of_forall fun y => (hFc y).aestronglyMeasurable)
      ((hFc x).intervalIntegrable 0 1)
      (hGc x).aestronglyMeasurable
      (.of_forall fun s hs y hy => hC (y,s) ⟨ball_subset_closedBall hy,uIoc_subset_uIcc hs⟩)
      (continuous_const.intervalIntegrable 0 1) (.of_forall fun s _ y _ => ?_)
    exact ((contDiff_infty_iff_fderiv.mp hF).1 (y,s)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y s)
  exact ⟨G,hG,hd⟩

/-- Integrating over a fixed compact interval preserves smoothness in the parameters. -/
theorem int_smooth9 (F : E × ℝ → V) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0:ℝ)..1, F (x,s)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    obtain ⟨_,_,hd⟩ := int_derivative9 F hF
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  | succ k ih =>
    obtain ⟨G,hG,hd⟩ := int_derivative9 F hF
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ s in (0:ℝ)..1, F (x,s)) =
      fun x => ∫ s in (0:ℝ)..1, G (x,s) from funext fun x => (hd x).fderiv]
    exact ih G hG

variable [FiniteDimensional ℝ V]

/-- Smooth division by a real parameter, with the auxiliary variables retained. -/
theorem div_smooth9 (f : ℝ × E → V) (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f (0,x) = 0) :
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧ ∀ t x, f (t,x) = t • g (t,x) := by
  letI := FiniteDimensional.complete ℝ V
  let F := fun z : (ℝ × E) × ℝ => fderiv ℝ f (z.2 * z.1.1, z.1.2) (1, 0)
  have hF : ContDiff ℝ ∞ F := by
    have ha : ContDiff ℝ ∞ (fun z : (ℝ × E) × ℝ => (z.2 * z.1.1, z.1.2)) :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst)
    exact ((contDiff_infty_iff_fderiv.mp hf).2.comp ha).clm_apply contDiff_const
  refine ⟨_,int_smooth9 F hF,?_⟩
  intro t x
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => f (r*t,x)) (t • F ((t,x),s)) s := by
    have hu : HasDerivAt (fun r : ℝ => (r*t,x)) (t • ((1,0) : ℝ × E)) s := by
      simpa [Prod.smul_mk] using
        (((hasDerivAt_id' s).mul_const t).prodMk (hasDerivAt_const s x))
    have h := ((contDiff_infty_iff_fderiv.mp hf).1 (s*t,x)).hasFDerivAt.comp_hasDerivAt s hu
    rw [map_smul] at h
    exact h
  have hc : Continuous (fun s => F ((t,x),s)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((hc.const_smul t).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul, one_mul, zero_mul, hz, sub_zero] at h
  exact h.symm

end ContactNN
end

/-! ## Smooth weighted rescaling and its limiting contact equation -/
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {s : Bool} {B : MapE ι}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

def horCL9 : Phase ι →L[ℝ] Horiz9 ι :=
  (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (Vec ι) ℝ).comp (ContinuousLinearMap.snd ℝ (Vec ι) (Vec ι × ℝ)))
def insCL9 : Horiz9 ι →L[ℝ] Phase ι :=
  (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).prod
    ((ContinuousLinearMap.snd ℝ (Vec ι) (Vec ι)).prod 0)
def tangent9 (B : MapE ι) : Mat9 ι := horCL9.comp ((fderiv ℝ B 0).comp insCL9)

theorem dil_curve9 (x : Phase ι) :
    HasDerivAt (fun t => dil7 t x) (ins9 (hor9 x)) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa [dil7,ins9,hor9] using (h.smul_const x.1).prodMk
    ((h.smul_const x.2.1).prodMk ((h.pow 2).mul_const x.2.2))

theorem orbit_deriv9 (h : ContDiff ℝ ∞ B) (x : Phase ι) :
    HasDerivAt (fun t => B (dil7 t x)) (fderiv ℝ B 0 (ins9 (hor9 x))) 0 := by
  have d := ((h.differentiable (by simp)) (dil7 0 x)).hasFDerivAt.comp_hasDerivAt 0
    (dil_curve9 x)
  rw [show dil7 (0:ℝ) x = 0 by simp [dil7]] at d
  exact d

/-- At a zero of t • g(t) with t=0 the derivative is g(0). -/
theorem first_coeff9 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {u : V} (df : HasDerivAt f u 0) (dg : DifferentiableAt ℝ g 0)
    (e : ∀ t, f t = t • g t) : g 0 = u := by
  have h := (hasDerivAt_id' (0:ℝ)).smul dg.hasDerivAt
  rw [show f = (fun t : ℝ => t) • g from funext e] at df
  simpa using h.unique df

def Divisible9 (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ f : ℝ × E → V, ContDiff ℝ ∞ f → (∀ x, f (0,x) = 0) →
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧ ∀ t x, f (t,x) = t • g (t,x)

theorem zoom9 (dh : Divisible9 (Phase ι) (Horiz9 ι)) (dz : Divisible9 (Phase ι) ℝ)
    (h : ContDiff ℝ ∞ B) (c : Contact s B) (z : B 0 = 0) :
    ∃ A : ℝ → MapE ι, ContDiff ℝ ∞ (Function.uncurry A) ∧
      (∀ t : ℝ, t ≠ 0 → A t = dil7 t⁻¹ ∘ B ∘ dil7 t) ∧
      (∀ x, hor9 (A 0 x) = tangent9 B (hor9 x)) := by
  let F : ℝ × Phase ι → Phase ι := fun y => B (dil7 y.1 y.2)
  have t : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => y.1) := contDiff_fst
  have w : ContDiff ℝ ∞ (fun y : ℝ × Phase ι => y.2) := contDiff_snd
  have sm : ContDiff ℝ ∞ F := h.comp ((t.smul w.fst).prodMk
    ((t.smul w.snd.fst).prodMk ((t.pow 2).mul w.snd.snd)))
  have f0 (x : Phase ι) : F (0,x) = 0 := by simp [F,dil7]; exact z
  obtain ⟨u,su,eu⟩ := dh (fun y => hor9 (F y)) (sm.fst.prodMk sm.snd.fst)
    (by intro x; dsimp only; rw [f0]; rfl)
  obtain ⟨v,sv,ev⟩ := dz (fun y => (F y).2.2) sm.snd.snd
    (by intro x; dsimp only; rw [f0]; rfl)
  have v0 (x : Phase ι) : v (0,x) = 0 := by
    have hv : ContDiff ℝ ∞ (fun t => v (t,x)) := sv.comp (contDiff_id.prodMk contDiff_const)
    have e := ((orbit_deriv9 h x).hasFDerivAt.snd.snd).hasDerivAt
    have ed : HasDerivAt (fun t => (F (t,x)).2.2) (fderiv ℝ B 0 (ins9 (hor9 x))).2.2 0 := by
      simpa [F] using e
    obtain ⟨a,_,_,ha⟩ := c 0
    have ez := ha (ins9 (hor9 x))
    simp [pull,alpha,pairing,z,ins9] at ez
    change (fderiv ℝ B 0 (ins9 (hor9 x))).2.2 = 0 at ez
    rw [ez] at ed
    exact first_coeff9 ed (hv.differentiable (by simp) 0) (fun t => ev t x)
  obtain ⟨k,sk,ek⟩ := dz v sv v0
  let A : ℝ → MapE ι := fun t x => ((u (t,x)).1, (u (t,x)).2, k (t,x))
  refine ⟨A,su.fst.prodMk (su.snd.prodMk sk),?_,?_⟩
  · intro r hr
    funext x
    have hx : (F (r,x)).1 = r • (u (r,x)).1 := congrArg Prod.fst (eu r x)
    have hp : (F (r,x)).2.1 = r • (u (r,x)).2 := congrArg Prod.snd (eu r x)
    change A r x = dil7 r⁻¹ (F (r,x))
    simp only [A,dil7,hx,hp,ev r x,ek r x,smul_eq_mul,inv_smul_smul₀ hr]
    simp [pow_two,← mul_assoc,hr]
  · intro x
    have hu : ContDiff ℝ ∞ (fun t => u (t,x)) := su.comp (contDiff_id.prodMk contDiff_const)
    have hd := (horCL9 (ι := ι)).hasFDerivAt.comp_hasDerivAt 0 (orbit_deriv9 h x)
    exact first_coeff9 hd (hu.differentiable (by simp) 0) (fun t => eu t x)

end ContactNN
end

/-! ## Identification of the weighted tangent map -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] {s : Bool} {B : MapE ι}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

private theorem zoom_conj_pull9 (db : Diffeo B) (cb : Contact s B)
    {t : ℝ} (ht : t ≠ 0) (x v : Phase ι) :
    pull (dil7 t⁻¹ ∘ B ∘ dil7 t) x v = pull B (dil7 t x) reeb * alpha x v := by
  let G := B ∘ dil7 t
  have hg := diffeo_comp7 db (dil_diffeo7 t ht)
  obtain ⟨a,_,_,e⟩ := cb (dil7 t x)
  rw [e,alpha_reeb,mul_one]
  change pull (dil7 t⁻¹ ∘ G) x v = _
  unfold pull
  rw [fderiv_comp x ((dil_diffeo7 t⁻¹ (inv_ne_zero ht)).1.differentiable (by simp) _)
    (hg.1.differentiable (by simp) _)]
  change pull (dil7 t⁻¹) (G x) (fderiv ℝ G x v) = _
  rw [dil_pull7]
  unfold G
  rw [fderiv_comp x (db.1.differentiable (by simp) _)
    ((dil_diffeo7 t ht).1.differentiable (by simp) _)]
  change _ * pull B (dil7 t x) (fderiv ℝ (dil7 t) x v) = _
  rw [e]
  change _ * (a * pull (dil7 t) x v) = _
  rw [dil_pull7,mul_left_comm,←mul_assoc (t⁻¹ ^ 2),←mul_pow,inv_mul_cancel₀ ht,one_pow,one_mul]

private theorem cont_alpha9 {u v : ℝ → Phase ι} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => alpha (u t) (v t)) :=
  hv.snd.snd.sub (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hu.snd.fst).mul ((continuous_apply i).comp hv.fst))

theorem zoom_limit9 (db : Diffeo B) (cb : Contact s B) (z : B 0 = 0)
    {A : ℝ → MapE ι} (sa : ContDiff ℝ ∞ (Function.uncurry A))
    (hA : ∀ t : ℝ, t ≠ 0 → A t = dil7 t⁻¹ ∘ B ∘ dil7 t) :
    A 0 0 = 0 ∧ ∀ x v, pull (A 0) x v = pull B 0 reeb * alpha x v := by
  have ac (x : Phase ι) : Continuous (fun t => A t x) :=
    sa.continuous.comp (continuous_id.prodMk continuous_const)
  constructor
  · have e : (fun t => A t 0) = (fun _ => 0) := by
      apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) (ac 0) continuous_const
      intro r hr
      have dz (s : ℝ) : dil7 s (0 : Phase ι) = 0 := by simp [dil7]
      simp only [hA r hr, Function.comp_apply,dz,z]
    exact congrFun e 0
  intro x v
  have fd : ContDiff ℝ ∞ (fun t => fderiv ℝ (A t) x) := sa.fderiv contDiff_const (by simp)
  have d : Continuous (fun t : ℝ => dil7 t x) :=
    (continuous_id.smul continuous_const).prodMk ((continuous_id.smul continuous_const).prodMk
      ((continuous_id.pow 2).mul continuous_const))
  have p : Continuous (fun t => pull (A t) x v) :=
    cont_alpha9 (ac x) (fd.continuous.clm_apply continuous_const)
  have q : Continuous (fun t => pull B (dil7 t x) reeb * alpha x v) :=
    (cont_alpha9 (db.1.continuous.comp d)
      (((db.1.continuous_fderiv (by simp)).comp d).clm_apply continuous_const)).mul continuous_const
  have e := Continuous.ext_on (dense_compl_singleton (0:ℝ)) p q (by
    intro t ht
    dsimp only
    rw [hA t ht,zoom_conj_pull9 db cb ht])
  have k := congrFun e 0
  rw [show dil7 0 x = 0 by simp [dil7]] at k
  exact k

/-- A horizontal projection and a prescribed pullback determine a lift fixing zero. -/
theorem normalized_unique9 {F G : MapE ι} (df : Differentiable ℝ F) (dg : Differentiable ℝ G)
    (zf : F 0 = 0) (zg : G 0 = 0)
    (hp : ∀ x v, pull F x v = pull G x v) (hh : ∀ x, hor9 (F x) = hor9 (G x)) : F = G := by
  have eq (x) : (F x).1 = (G x).1 := congrArg (fun u : Horiz9 ι => u.1) (hh x)
  have ep (x) : (F x).2.1 = (G x).2.1 := congrArg (fun u : Horiz9 ι => u.2) (hh x)
  let d (x : Phase ι) := (F x).2.2 - (G x).2.2
  have hd : Differentiable ℝ d := df.snd.snd.sub dg.snd.snd
  have dz (x : Phase ι) : fderiv ℝ d x = 0 := by
    have qf := (df x).hasFDerivAt.fst
    rw [show (fun y => (F y).1) = (fun y => (G y).1) from funext eq] at qf
    have diff := qf.unique (dg x).hasFDerivAt.fst
    have h := (df x).hasFDerivAt.snd.snd.fun_sub (dg x).hasFDerivAt.snd.snd
    change HasFDerivAt d _ x at h
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    have qv : (fderiv ℝ F x v).1 = (fderiv ℝ G x v).1 := DFunLike.congr_fun diff v
    have e := hp x v
    unfold pull alpha at e
    rw [ep,qv] at e
    change (fderiv ℝ F x v).2.2 - (fderiv ℝ G x v).2.2 = 0
    linarith
  funext x
  refine Prod.ext (eq x) (Prod.ext (ep x) ?_)
  have hx := is_const_of_fderiv_eq_zero hd dz x 0
  simpa [d,zf,zg,sub_eq_zero] using hx

theorem weighted_tangent9 (db : Diffeo B) (cb : Contact s B) (z : B 0 = 0) :
    ∃ (A : ℝ → MapE ι) (M : Mat9 ι) (a : ℝ), ContDiff ℝ ∞ (Function.uncurry A) ∧
      (∀ t : ℝ, t ≠ 0 → A t = dil7 t⁻¹ ∘ B ∘ dil7 t) ∧
      0 < a ∧ (s = true → a = 1) ∧ SympScale9 M a ∧ A 0 = linLift9 M a := by
  obtain ⟨A,sa,ha,hor⟩ := zoom9 div_smooth9 div_smooth9 db.1 cb z
  obtain ⟨zA,hp⟩ := zoom_limit9 db cb z sa ha
  obtain ⟨a,pa,strict,h⟩ := cb 0
  have e : pull B 0 reeb = a := by rw [h,alpha_reeb,mul_one]
  rw [e] at hp
  have sm : ContDiff ℝ ∞ (A 0) := sa.comp (contDiff_const.prodMk contDiff_id)
  have hm := sympScale_of_pull9 sm hp hor
  refine ⟨A,tangent9 B,a,sa,ha,pa,strict,hm,?_⟩
  apply normalized_unique9 (sm.differentiable (by simp))
    ((linLift9_fixed _ _).differentiable (by simp)) zA
  · simp [linLift9,show hor9 (0 : Phase ι) = 0 from rfl,pairing]
  · intro x v
    rw [hp,linLift9_pull hm]
  · exact hor

end ContactNN
end

/-! ## Smooth paths of symplectic and positively conformally symplectic matrices -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1400000

theorem sp_path9 {M : Mat9 ι} (hm : SympScale9 M 1) : SPPath9 M :=
  sp_all9 pair_step9 sp_comp9 (sp_id9 ι) hm

omit [DecidableEq ι] in
theorem scale_smul9 {M : Mat9 ι} {a : ℝ} (hm : SympScale9 M a) (b : ℝ) :
    SympScale9 (b • M) (b^2 * a) := by
  intro v w
  simp only [ContinuousLinearMap.smul_apply,trs_smulL9,trs_smulR9,hm v w]
  ring

theorem matrix_path9 {M : Mat9 ι} {a : ℝ} (ha : 0 < a) (hm : SympScale9 M a) :
    ∃ (N : ℝ → Mat9 ι) (b : ℝ → ℝ), ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ b ∧
      N 0 = ContinuousLinearMap.id ℝ _ ∧ b 0 = 1 ∧ N 1 = M ∧ b 1 = a ∧
      ∀ t, SympScale9 (N t) (b t) ∧ 0 < b t ∧ (a = 1 → b t = 1) := by
  let u := Real.sqrt a
  have pu : 0 < u := Real.sqrt_pos.2 ha
  have sq : u^2 = a := Real.sq_sqrt ha.le
  have hs := scale_smul9 hm u⁻¹
  rw [inv_pow,sq,inv_mul_cancel₀ ha.ne'] at hs
  obtain ⟨S,sm,s0,s1,hS⟩ := sp_path9 hs
  let g : ℝ → ℝ := fun t => Real.exp (t * Real.log u)
  have sg : ContDiff ℝ ∞ g := (contDiff_id.mul contDiff_const).exp
  have g0 : g 0 = 1 := by simp [g]
  have g1 : g 1 = u := by simp [g, Real.exp_log pu]
  refine ⟨fun t => g t • S t,fun t => g t ^ 2,sg.smul sm,sg.pow 2,?_,?_,?_,?_,?_⟩
  · dsimp only; rw [s0,g0,one_smul]
  · simp [g0]
  · dsimp only; rw [s1,g1,smul_inv_smul₀ pu.ne']
  · dsimp only; rw [g1,sq]
  · intro t
    refine ⟨by simpa using scale_smul9 (hS t) (g t), pow_pos (Real.exp_pos _) _,?_⟩
    intro a1
    simp [g,u,a1]
end ContactNN
end

/-! ## The global contact Alexander isotopy -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

theorem inverse_lift_path9 {s : Bool} {M : Mat9 ι} {a : ℝ} (ha : 0 < a)
    (hs : s = true → a = 1) (hm : SympScale9 M a) :
    ∃ P : ℝ → MapE ι, ContDiff ℝ ∞ (Function.uncurry P) ∧
      linLift9 M a ∘ P 0 = id ∧ P 1 = id ∧ ∀ t, Diffeo (P t) ∧ Contact s (P t) := by
  classical
  have bij := bijective_of_sympScale9 ha hm
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  let K := e.symm.toContinuousLinearMap
  have hK (v : Horiz9 ι) : M (K v) = v := e.apply_symm_apply v
  have symK : SympScale9 K a⁻¹ := by
    intro v w
    have h := hm (K v) (K w)
    rw [hK,hK] at h
    rw [h, inv_mul_cancel_left₀ ha.ne']
  obtain ⟨N,b,dN,db,n0,b0,n1,b1,good⟩ := matrix_path9 (inv_pos.mpr ha) symK
  let P : ℝ → MapE ι := fun t => linLift9 (N (1-t)) (b (1-t))
  have dt : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
  refine ⟨P, linLift9_smooth (dN.comp dt) (db.comp dt),?_,?_,?_⟩
  · funext x
    simp only [Function.comp_apply,P,sub_zero,n1,b1]
    exact linLift9_comp hK (mul_inv_cancel₀ ha.ne') x
  · funext x
    simp [P,n0,b0,linLift9,hor9]
  · intro t
    obtain ⟨ht,pt,st⟩ := good (1-t)
    exact ⟨linLift9_diffeo (bijective_of_sympScale9 pt ht) pt,fun x =>
      ⟨b (1-t),pt,fun h => st (by rw [hs h,inv_one]),linLift9_pull ht x⟩⟩

/-- All dilation and lift data, for arbitrary signed parameters, with no geometric input. -/
theorem alexander9 (ι : Type) [Fintype ι] (s : Bool) : AlexanderData ι s := by
  intro B df cf z
  obtain ⟨A,M,a,sa,form,pa,hs,hm,h0⟩ := weighted_tangent9 df cf z
  obtain ⟨P,sp,hp,h1,good⟩ := inverse_lift_path9 pa hs hm
  exact ⟨A,P,form,fun _ _ => sa.contDiffOn,sp,h0.symm ▸ hp,h1,good⟩

/-- Every positive contact diffeomorphism admits a contact isotopy.
For a strict map the isotopy is strict. -/
theorem L42 {F : MapE ι} {s : Bool} (hf : Diffeo F) (hc : Contact s F) :
    ∃ θ, PathTo s F θ := path_of_data9 (alexander9 ι s) hf hc
end ContactNN
end

namespace ContactNN
variable {ι : Type} [Fintype ι] {ψ : MapE ι}
theorem diffeo_onto_tangent (hψ : Diffeo ψ) (x : Phase ι) :
    Function.Surjective (fderiv ℝ ψ x) := by
  obtain ⟨df,G,dg,left,right⟩ := hψ
  have eq : ψ ∘ G = id := funext right
  have d := fderiv_comp (𝕜 := ℝ) (ψ x)
    (df.differentiable (by simp) (G (ψ x))) (dg.differentiable (by simp) (ψ x))
  rw [eq,fderiv_id,left x] at d
  intro v
  exact ⟨fderiv ℝ G (ψ x) v,congrArg (fun L : Phase ι →L[ℝ] Phase ι => L v) d.symm⟩
end ContactNN
/-! ## Inverse7 -/
section
noncomputable section
namespace ContactNN
open Filter Topology Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

theorem rightInverse_smooth7 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : E → E} (s : ContDiff ℝ ∞ F) (l : Function.LeftInverse G F)
    (r : Function.RightInverse G F) (b : ∀ x, Function.Bijective (fderiv ℝ F x)) :
    ContDiff ℝ ∞ G := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x,rfl⟩ := r.surjective y
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr (b x).1) (LinearMap.range_eq_top.mpr (b x).2)
  have d : HasFDerivAt F (A : E →L[ℝ] E) x := (s.differentiable (by simp) x).hasFDerivAt
  have h : ContDiffAt ℝ ∞ F x := s.contDiffAt
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let P := h.toOpenPartialHomeomorph F d hn
  have ht : F x ∈ P.target := h.image_mem_toOpenPartialHomeomorph_target d hn
  apply (h.to_localInverse d hn).congr_of_eventuallyEq
  filter_upwards [P.open_target.mem_nhds ht] with y hy
  exact l.injective ((r y).trans (P.right_inv hy).symm)

theorem full_inverse7 {θ : ℝ → MapE ι}
    (s : ContDiff ℝ ∞ (Function.uncurry θ)) (hd : ∀ t, Diffeo (θ t)) :
    ∃ η : ℝ → MapE ι, ContDiff ℝ ∞ (Function.uncurry η) ∧
      ∀ t, Function.LeftInverse (η t) (θ t) ∧ Function.RightInverse (η t) (θ t) := by
  choose η hη l r using fun t => (hd t).2
  let F : ℝ × Phase ι → ℝ × Phase ι := fun z => (z.1,θ z.1 z.2)
  let G : ℝ × Phase ι → ℝ × Phase ι := fun z => (z.1,η z.1 z.2)
  have sf : ContDiff ℝ ∞ F := contDiff_fst.prodMk s
  have lf : Function.LeftInverse G F := fun z => Prod.ext rfl (l _ z.2)
  have rf : Function.RightInverse G F := fun z => Prod.ext rfl (r _ z.2)
  have bf : ∀ z, Function.Bijective (fderiv ℝ F z) := by
    rintro ⟨t,x⟩
    let A := fderiv ℝ F (t,x)
    let D := fderiv ℝ (θ t) x
    have a := (sf.differentiable (by simp) (t,x)).hasFDerivAt
    have fst (v : ℝ × Phase ι) : (A v).1 = v.1 :=
      DFunLike.congr_fun (a.fst.unique (hasFDerivAt_fst (𝕜 := ℝ))) v
    have snd (v : Phase ι) : (A (0,v)).2 = D v := by
      have q := a.snd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      exact DFunLike.congr_fun (q.unique (((hd t).1.differentiable (by simp)) x).hasFDerivAt) v
    have inv (v : Phase ι) : fderiv ℝ (η t) (θ t x) (D v) = v := by
      have d := (((hη t).differentiable (by simp) _).hasFDerivAt.comp x
        ((hd t).1.differentiable (by simp) x).hasFDerivAt)
      rw [show η t ∘ θ t = id from funext (l t)] at d
      exact DFunLike.congr_fun (d.unique (hasFDerivAt_id (𝕜 := ℝ) x)) v
    constructor
    · suffices k : ∀ v, A v = 0 → v = 0 by
        intro v w e
        exact sub_eq_zero.mp (k (v-w) (by rw [map_sub]; exact sub_eq_zero.mpr e))
      rintro ⟨u,v⟩ h
      have u0 : u = 0 := (fst _).symm.trans (congrArg Prod.fst h)
      subst u
      have v0 : D v = 0 := (snd _).symm.trans (congrArg Prod.snd h)
      rw [← inv v,v0,map_zero]
      rfl
    · rintro ⟨u,w⟩
      obtain ⟨v,hv⟩ := diffeo_onto_tangent (hd t) x (w - (A (u,0)).2)
      refine ⟨(u,0)+(0,v),Prod.ext (by rw [fst]; simp) ?_⟩
      change (A ((u,0)+(0,v))).2 = w
      change D v = _ at hv
      rw [map_add,Prod.snd_add,snd,hv,add_sub_cancel]
  exact ⟨η,(rightInverse_smooth7 sf lf rf bf).snd,fun t => ⟨l t,r t⟩⟩
end ContactNN
end
end
end

/-! # Generator.lean -/
section

/-! # The Hamiltonian generating a smooth contact isotopy -/
noncomputable section
namespace ContactNN
open scoped ContDiff
open Filter Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ → E → F} {t : ℝ} {x : E}

theorem smooth_at_spatial_diff {z : ℝ × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry B) z) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => fderiv ℝ (B s))) z := by
  have k : ContDiffAt ℝ ∞ (fun p : (ℝ × E) × E => B p.1.1 p.2) (z,z.2) :=
    h.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := fun p : ℝ × E => B p.1) (g := Prod.snd)
    k contDiffAt_snd (by simp)

theorem smooth_spatial_n (m : ℕ) {z : ℝ × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry B) z) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ m (B p.1) p.2) z := by
  induction m generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z h
  | succ m ih =>
    have a := ih (smooth_at_spatial_diff h)
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z a

theorem mixed_spatial_diff {v : E → F}
    (h : ContDiffAt ℝ 2 (Function.uncurry B) (t,x))
    (ode : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => B s y) (v y) t) :
    HasDerivAt (fun s => fderiv ℝ (B s) x) (fderiv ℝ v x) t := by
  let b := Function.uncurry B
  let i := ContinuousLinearMap.inr ℝ ℝ E
  let e : ℝ × E := (1,0)
  have hh : ∀ᶠ z in 𝓝 (t,x), DifferentiableAt ℝ b z :=
    (h.eventually (by simp)).mono fun _ hu => hu.differentiableAt (by norm_num)
  have dx := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  have dt := (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
  have h2 := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have htime := (h2.comp_hasDerivAt t dt).clm_comp (hasDerivAt_const t i)
  have eV : v =ᶠ[𝓝 x] (fun y => fderiv ℝ b (t,y) e) := by
    filter_upwards [ode,dx.continuousAt.tendsto.eventually hh] with y oy dy
    have q := dy.hasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt
    exact oy.unique q
  have hv := ((h2.comp x dx).clm_apply (hasFDerivAt_const (𝕜 := ℝ) e x)).congr_of_eventuallyEq eV
  have eB : (fun s => fderiv ℝ (B s) x) =ᶠ[𝓝 t] (fun s => (fderiv ℝ b (s,x)).comp i) := by
    filter_upwards [dt.continuousAt.tendsto.eventually hh] with s ds
    exact (ds.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)).fderiv
  have sym := h.isSymmSndFDerivAt (by simp)
  have ident : fderiv ℝ v x = ((fderiv ℝ (fderiv ℝ b) (t,x)) e).comp i := by
    rw [hv.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add]
    exact sym (i w) e
  rw [ident]
  rw [ContinuousLinearMap.comp_zero, add_zero] at htime
  exact htime.congr_of_eventuallyEq eB

end
end ContactNN
end
section
noncomputable section
namespace ContactNN
open Filter Topology Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

theorem alpha_variation {P Q : ℝ → Phase ι} {p q : Phase ι} {t : ℝ}
    (d : HasDerivAt P p t) (e : HasDerivAt Q q t) :
    HasDerivAt (fun u => alpha (P u) (Q u))
      (alpha (P t) q - pairing p.2.1 (Q t).1) t := by
  have dp : HasDerivAt (fun u => (P u).2.1) p.2.1 t :=
    by simpa using d.hasFDerivAt.snd.fst.hasDerivAt
  have dq : HasDerivAt (fun u => (Q u).1) q.1 t := by simpa using e.hasFDerivAt.fst.hasDerivAt
  have dz : HasDerivAt (fun u => (Q u).2.2) q.2.2 t :=
    by simpa using e.hasFDerivAt.snd.snd.hasDerivAt
  have du (i : ι) := (hasFDerivAt_apply (𝕜 := ℝ) i (P t).2.1).comp_hasDerivAt _ dp
  have dv (i : ι) := (hasFDerivAt_apply (𝕜 := ℝ) i (Q t).1).comp_hasDerivAt _ dq
  have dpair : HasDerivAt (fun u => pairing (P u).2.1 (Q u).1)
      (pairing p.2.1 (Q t).1 + pairing (P t).2.1 q.1) t := by
    simpa [pairing,Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (du i).mul (dv i))
  unfold alpha
  rw [sub_sub,add_comm]
  exact dz.sub dpair

def lieAlpha7 (Y : MapE ι) (x v : Phase ι) :=
  alpha x (fderiv ℝ Y x v) - pairing (Y x).2.1 v.1

theorem pull_variation {θ : ℝ → MapE ι} (s : ContDiff ℝ ∞ (Function.uncurry θ))
    (t : ℝ) {Y : MapE ι} (d : Differentiable ℝ Y)
    (k : ∀ x, HasDerivAt (fun u => θ u x) (Y (θ t x)) t) (x v : Phase ι) :
    HasDerivAt (fun u => pull (θ u) x v)
      (lieAlpha7 Y (θ t x) (fderiv ℝ (θ t) x v)) t := by
  have sm : ContDiff ℝ ∞ (θ t) := s.comp (contDiff_const.prodMk contDiff_id)
  have h := mixed_spatial_diff (B := θ) (t := t) (x := x) (v := Y ∘ θ t)
    (s.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (Eventually.of_forall k)
  rw [fderiv_comp x (d _) (sm.differentiable (by simp) x)] at h
  have g := h.clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at g
  exact alpha_variation (k x) g

theorem pull_factor7 {θ : ℝ → MapE ι} (s : ContDiff ℝ ∞ (Function.uncurry θ))
    {b : Bool} (ht : ∀ t, Diffeo (θ t) ∧ Contact b (θ t))
    (t : ℝ) {Y : MapE ι} (d : Differentiable ℝ Y)
    (k : ∀ x, HasDerivAt (fun u => θ u x) (Y (θ t x)) t) (x : Phase ι) :
    ∃ a : ℝ, (b = true → a = 0) ∧ ∀ v, lieAlpha7 Y (θ t x) v = a * alpha (θ t x) v := by
  let rhoT := fun u => pull (θ u) x reeb
  have e (u : ℝ) : 0 < rhoT u ∧ (b = true → rhoT u = 1) ∧ ∀ v, pull (θ u) x v = rhoT u * alpha x v := by
    obtain ⟨l,hl,sb,eq⟩ := (ht u).2 x
    have er : rhoT u = l := by unfold rhoT; rw [eq,alpha_reeb,mul_one]
    rw [er]
    exact ⟨hl,sb,eq⟩
  have h := pull_variation s t d k x reeb
  change HasDerivAt rhoT _ t at h
  refine ⟨deriv rhoT t / rhoT t,fun hb => ?_,fun v => ?_⟩
  · have f : rhoT = fun _ => 1 := funext fun u => (e u).2.1 hb
    simp [f]
  · obtain ⟨w,rfl⟩ := diffeo_onto_tangent (ht t).1 x v
    have g := h.mul_const (alpha x w)
    have i := (pull_variation s t d k x w).unique (g.congr_of_eventuallyEq
      (Eventually.of_forall fun u => (e u).2.2 w))
    change _ = _ * pull (θ t) x w
    rw [i,(e t).2.2,h.deriv,← mul_assoc,div_mul_cancel₀ _ (e t).1.ne']

variable [DecidableEq ι]

theorem cartan_variation {Y : MapE ι} (d : Differentiable ℝ Y) {f : Ham ι}
    (df : Differentiable ℝ f) (eq : ∀ x, f x = alpha x (Y x)) (x v : Phase ι) :
    differential f x v + dalpha (Y x) v = lieAlpha7 Y x v := by
  let c : ℝ → Phase ι := fun t => x + t • v
  have z : c 0 = x := by simp [c]
  have h : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have d1 := (df _).hasFDerivAt.comp_hasDerivAt _ h
  have d2 := alpha_variation h ((d _).hasFDerivAt.comp_hasDerivAt _ h)
  have e := d1.unique (d2.congr_of_eventuallyEq (Eventually.of_forall fun u => eq (c u)))
  simp only [Function.comp_apply,z] at e
  have sym (p q : Vec ι) : pairing p q = pairing q p := by simp [pairing,mul_comm]
  rw [derivative_formula df,e,lieAlpha7,dalpha,sym (Y x).1,sym v.1]
  ring

theorem smooth_generator7 {F : MapE ι} {s : Bool} {θ} (p : PathTo s F θ) :
    ∃ H : ℝ → Ham ι, ContDiff ℝ ∞ (Function.uncurry H) ∧ (∀ t, SmoothH s (H t)) ∧
    ∀ t x, HasDerivAt (fun u => θ u x) (field (H t) (θ t x)) t := by
  let B := Function.uncurry θ
  have sm : ContDiff ℝ ∞ B := p.1
  have ht := p.2.2.2
  obtain ⟨η,hη,i⟩ := full_inverse7 sm (fun t => (ht t).1)
  let V := fun t x => fderiv ℝ B (t,x) ((1:ℝ),0)
  have sv : ContDiff ℝ ∞ (Function.uncurry V) :=
    (sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let Y := fun t x => V t (η t x)
  have sy : ContDiff ℝ ∞ (Function.uncurry Y) := sv.comp (contDiff_fst.prodMk hη)
  let H := fun t x => alpha x (Y t x)
  have sh : ContDiff ℝ ∞ (Function.uncurry H) :=
    sy.snd.snd.sub (ContDiff.sum fun j _ =>
      (contDiff_pi.mp contDiff_snd.snd.fst j).mul (contDiff_pi.mp sy.fst j))
  have sh' (t : ℝ) : ContDiff ℝ ∞ (H t) := sh.comp (contDiff_const.prodMk contDiff_id)
  have v (t : ℝ) (x : Phase ι) : HasDerivAt (fun u => θ u x) (Y t (θ t x)) t := by
    unfold Y
    rw [(i t).1 x]
    exact ((sm.differentiable (by simp)) (t,x)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have iden (t : ℝ) (y : Phase ι) : Y t y = field (H t) y ∧ (s = true → dz (H t) y = 0) := by
    have sd : ContDiff ℝ ∞ (Y t) := sy.comp (contDiff_const.prodMk contDiff_id)
    have d := sd.differentiable (by simp)
    obtain ⟨x,rfl⟩ := (i t).2.surjective y
    obtain ⟨a,ha,h⟩ := pull_factor7 sm ht t d (v t) x
    have q := (L15 (H t) (θ t x) (Y t (θ t x)) a).mp ⟨rfl,fun w =>
      (cartan_variation d ((sh' t).differentiable (by simp)) (fun _ => rfl) _ w).trans (h w)⟩
    exact ⟨q.1,fun hs => q.2.symm.trans (ha hs)⟩
  refine ⟨H,sh,fun t => ⟨sh' t,?_⟩,fun t x => ?_⟩
  · intro hs q pp z
    let g : ℝ → ℝ := fun u => H t (q,pp,u)
    have d (u : ℝ) : DifferentiableAt ℝ g u :=
      (((sh' t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_const u q).prodMk ((hasDerivAt_const u pp).prodMk
          (hasDerivAt_id' u)))).differentiableAt
    exact is_const_of_deriv_eq_zero d (fun u => (iden t (q,pp,u)).2 hs) z 0
  · rw [← (iden t (θ t x)).1]
    exact v t x

end ContactNN
end
end
end

/-! # Jets.lean -/
section

/-! ## Jets7 -/
section
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℕ} {x : ℕ → X} {a : X} {u : ℕ → X → Y} {f : X → Y}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

/-- Convergence of jets at a sequence of points. -/
structure Follows7 (r : ℕ) (x : ℕ → X) (a : X) (u : ℕ → X → Y) (f : X → Y) : Prop where
  reg : ∀ n, ContDiff ℝ r (u n)
  lim : ContDiff ℝ r f
  jet : ∀ j : ℕ, j ≤ r → Tendsto (fun n => iteratedFDeriv ℝ j (u n) (x n)) atTop
    (𝓝 (iteratedFDeriv ℝ j f a))

theorem Follows7.val (h : Follows7 r x a u f) :
    Tendsto (fun n => u n (x n)) atTop (𝓝 (f a)) := by
  have e := h.jet 0 (Nat.zero_le _)
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at e
  have t := ((continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _).comp e
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using t

theorem Follows7.fixed (ha : Tendsto x atTop (𝓝 a)) (hf : ContDiff ℝ r f) :
    Follows7 r x a (fun _ => f) f :=
  ⟨fun _ => hf,hf,fun _ hj => (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousAt.tendsto.comp ha⟩

theorem Follows7.lower (h : Follows7 (r+1) x a u f) : Follows7 r x a u f :=
  ⟨fun n => (h.reg n).of_le (by simp),h.lim.of_le (by simp),fun j hj => h.jet j (by omega)⟩

theorem Follows7.diff (h : Follows7 (r+1) x a u f) :
    Follows7 r x a (fun n => fderiv ℝ (u n)) (fderiv ℝ f) := by
  refine ⟨fun n => (h.reg n).fderiv_right (by simp),h.lim.fderiv_right (by simp),?_⟩
  intro j hj
  have t := h.jet (j+1) (by omega)
  simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply] at t
  have d := ((continuousMultilinearCurryRightEquiv' ℝ j X Y).continuous.tendsto _).comp t
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using d

theorem Follows7.add {v : ℕ → X → Y} {g : X → Y}
    (h : Follows7 r x a u f) (l : Follows7 r x a v g) :
    Follows7 r x a (fun n => u n + v n) (f+g) := by
  refine ⟨fun n => (h.reg n).add (l.reg n),h.lim.add l.lim,?_⟩
  intro j hj
  have e : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  simp only [iteratedFDeriv_add_apply ((h.reg _).of_le e).contDiffAt
    ((l.reg _).of_le e).contDiffAt,
    iteratedFDeriv_add_apply (h.lim.of_le e).contDiffAt (l.lim.of_le e).contDiffAt]
  exact (h.jet j hj).add (l.jet j hj)

theorem Follows7.comp {v : ℕ → Y → Z} {g : Y → Z}
    (h : Follows7 r x a u f)
    (l : Follows7 r (fun n => u n (x n)) (f a) v g) :
    Follows7 r x a (fun n => v n ∘ u n) (g ∘ f) := by
  refine ⟨fun n => (l.reg n).comp (h.reg n),l.lim.comp h.lim,?_⟩
  intro j hj
  have e : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  simp only [iteratedFDeriv_comp (l.reg _).contDiffAt (h.reg _).contDiffAt e,
    iteratedFDeriv_comp l.lim.contDiffAt h.lim.contDiffAt e]
  unfold FormalMultilinearSeries.taylorComp
  apply tendsto_finset_sum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ X Y Z
  have w := l.jet c.length (c.length_le.trans hj)
  have z : Tendsto (fun n => fun i : Fin c.length =>
      iteratedFDeriv ℝ (c.partSize i) (u n) (x n)) atTop
      (𝓝 (fun i => iteratedFDeriv ℝ (c.partSize i) f a)) :=
    tendsto_pi_nhds.mpr (fun i => h.jet _ ((c.partSize_le i).trans hj))
  have k := (B.flipMultilinear.cont.tendsto _).comp z
  exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (k.prodMk_nhds w)

theorem Follows7.post {g : Y → Z} (h : Follows7 r x a u f) (hg : ContDiff ℝ r g) :
    Follows7 r x a (fun n => g ∘ u n) (g ∘ f) := h.comp (.fixed h.val hg)

theorem Follows7.pair {v : ℕ → X → Z} {g : X → Z}
    (h : Follows7 r x a u f) (l : Follows7 r x a v g) :
    Follows7 r x a (fun n t => (u n t,v n t)) (fun t => (f t,g t)) := by
  have d := (h.post (ContinuousLinearMap.inl ℝ Y Z).contDiff).add
    (l.post (ContinuousLinearMap.inr ℝ Y Z).contDiff)
  simpa [Function.comp_def,Pi.add_def,Prod.mk_add_mk] using d

end ContactNN
end
end

/-! ## Uniform7 -/
section
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ} {x : ℕ → X} {a : X}
    {u : ℕ → X → Y} {f : X → Y}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

theorem Follows7.small {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 a)) (hf : ContDiff ℝ r f) (hu : ∀ n, ContDiff ℝ r (u n))
    (h : ∀ n j, j ≤ r → dist (iteratedFDeriv ℝ j (u n) (x n))
      (iteratedFDeriv ℝ j f (x n)) < d n) : Follows7 r x a u f := by
  refine ⟨hu,hf,fun j hj => ?_⟩
  have t := (Follows7.fixed hx hf).jet j hj
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos he)),
    (Metric.tendsto_nhds.mp t) _ (half_pos he)] with n h₁ h₂
  have h₃ : dist (iteratedFDeriv ℝ j (u n) (x n)) (iteratedFDeriv ℝ j f (x n)) < ε/2 :=
    (h n j hj).trans h₁
  exact (dist_triangle _ (iteratedFDeriv ℝ j f (x n)) _).trans_lt
    ((add_lt_add h₃ h₂).trans_eq (add_halves ε))

theorem Follows7.cut {k : ℕ} (h : Follows7 r x a u f) (hk : k ≤ r) : Follows7 k x a u f :=
  ⟨fun n => (h.reg n).of_le (by exact_mod_cast hk),h.lim.of_le (by exact_mod_cast hk),
    fun j hj => h.jet j (hj.trans hk)⟩

end ContactNN
end
end

/-! ## LiftBound7 -/
section
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

private def getGrad7 (D : Vec ι →L[ℝ] ℝ) : Vec ι := fun i => D (Pi.single i 1)

private theorem grad_smooth7 : ContDiff ℝ r (getGrad7 (ι := ι)) := by
  refine contDiff_pi.mpr (fun i => ?_)
  exact (contDiff_id (E := Vec ι →L[ℝ] ℝ)).clm_apply contDiff_const

private def doLift7 (y : Phase ι × ℝ × ℝ × Vec ι × Vec ι) : Phase ι :=
  (y.1.1, Real.exp y.2.1 • (y.1.2.1 + y.1.2.2 • y.2.2.2.1) + y.2.2.2.2,
    Real.exp y.2.1 * y.1.2.2 + y.2.2.1)

omit [DecidableEq ι] in
private theorem doLift7_smooth : ContDiff ℝ r (doLift7 (ι := ι)) := by
  have h : ContDiff ℝ r (id : (Phase ι × ℝ × ℝ × Vec ι × Vec ι) → _) := contDiff_id
  have e := h.snd.fst.exp
  have p := (e.smul (h.fst.snd.fst.add (h.fst.snd.snd.smul h.snd.snd.snd.fst))).add h.snd.snd.snd.snd
  exact h.fst.fst.prodMk (p.prodMk ((e.mul h.fst.snd.snd).add h.snd.snd.fst))

omit [DecidableEq ι] in
private theorem leg_regular7 : ContDiff ℝ r (legendre (ι := ι)) ∧
    ContDiff ℝ r (unlegendre (ι := ι)) := by
  have h : ContDiff ℝ r (id : MapE ι) := contDiff_id
  have dot {f g : Phase ι → Vec ι} (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
      ContDiff ℝ r (fun x => pairing (f x) (g x)) :=
    ContDiff.sum fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg i)
  exact ⟨h.snd.fst.prodMk (h.fst.neg.prodMk (h.snd.snd.sub (dot h.snd.fst h.fst))),
    h.snd.fst.neg.prodMk (h.fst.prodMk (h.snd.snd.sub (dot h.fst h.snd.fst)))⟩

theorem affine_limit7 {x : ℕ → Phase ι} {a : Phase ι} (hx : Tendsto x atTop (𝓝 a))
    {u v : ℕ → Vec ι → ℝ} {ρ c : Vec ι → ℝ}
    (hu : Follows7 (r+1) (fun n => (x n).1) a.1 u ρ)
    (hv : Follows7 (r+1) (fun n => (x n).1) a.1 v c) :
    Follows7 r x a (fun n => affine (u n) (v n)) (affine ρ c) := by
  have f := Follows7.fixed hx (contDiff_id (𝕜 := ℝ) (n := (r : WithTop ℕ∞)))
  have q := Follows7.fixed hx (contDiff_fst (𝕜 := ℝ) (n := (r : WithTop ℕ∞)))
  have k := hu.lower.pair (hv.lower.pair ((hu.diff.post grad_smooth7).pair (hv.diff.post grad_smooth7)))
  exact (f.pair (q.comp k)).post doLift7_smooth

def input7 (side : Bool) (x : Phase ι) := if side then x.2.1 else x.1

theorem lift_limit7 (side : Bool) {x : ℕ → Phase ι} {a : Phase ι} (hx : Tendsto x atTop (𝓝 a))
    {u v : ℕ → Vec ι → ℝ} {ρ c : Vec ι → ℝ}
    (hu : Follows7 (r+1) (input7 side ∘ x) (input7 side a) u ρ)
    (hv : Follows7 (r+1) (input7 side ∘ x) (input7 side a) v c) :
    Follows7 r x a (fun n => liftMap side (u n) (v n)) (liftMap side ρ c) := by
  cases side
  · exact affine_limit7 hx hu hv
  · obtain ⟨hl,hi⟩ := leg_regular7 (ι := ι) (r := r)
    have j := Follows7.fixed hx hl
    exact (j.comp (affine_limit7 j.val hu hv)).post hi


end ContactNN
end
end
end

/-! # Approximation.lean -/
section

/-! # The local finite-order approximation predicate

The tests use the Fréchet version of the compact norm. A compact
set can be enclosed in a closed ball and a closed ball is compact.
The sequences below carry simultaneous control at orders 0 through r.
-/
noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℕ} {f : X → Y} {C D : (X → Y) → Prop}

def Near (r : ℕ) (C : (X → Y) → Prop) (f : X → Y) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ g, C g ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ r →
      dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j f x) < ε

theorem near_balls [ProperSpace X] : Near r C f ↔ ∀ R : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ g, C g ∧ ∀ x ∈ Metric.closedBall (0:X) R, ∀ j : ℕ, j ≤ r →
      dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j f x) < ε := by
  constructor
  · exact fun h R => h _ (isCompact_closedBall _ R)
  intro h K hK ε he
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨g,hg,eg⟩ := h R ε he
  exact ⟨g,hg,fun x hx => eg x (hR hx)⟩

theorem Near.of_mem (h : C f) : Near r C f :=
  fun _ _ _ he => ⟨f,h,fun _ _ _ _ => by simpa using he⟩

theorem Near.trans (h : Near r C f) (hD : ∀ g, C g → Near r D g) : Near r D f := by
  intro K hK ε he
  obtain ⟨g,hg,eg⟩ := h K hK _ (half_pos he)
  obtain ⟨u,hu,eu⟩ := hD g hg K hK _ (half_pos he)
  exact ⟨u,hu,fun x hx j hj => (dist_triangle _ (iteratedFDeriv ℝ j g x) _).trans_lt
    ((add_lt_add (eu x hx j hj) (eg x hx j hj)).trans_eq (add_halves ε))⟩

theorem Near.mono (h : Near r C f) (hD : ∀ g, C g → D g) : Near r D f :=
  h.trans fun g hg => .of_mem (hD g hg)

/-- Sequential test allowing both the base point and the index to vary. -/
def JetLimit (r : ℕ) (u : ℕ → X → Y) (f : X → Y) : Prop :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
    ∀ (x : ℕ → X) (a : X), Tendsto x atTop (𝓝 a) → Follows7 r x a (u ∘ k) f

theorem close_eventually {x : ℕ → X} {a : X} {u : ℕ → X → Y}
    (hx : Tendsto x atTop (𝓝 a)) (h : Follows7 r x a u f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : ℕ, j ≤ r →
      dist (iteratedFDeriv ℝ j (u n) (x n)) (iteratedFDeriv ℝ j f (x n)) < ε := by
  apply (eventually_all_finite (Set.finite_Iic r)).mpr
  intro j hj
  have t := (h.jet j hj).dist ((Follows7.fixed hx h.lim).jet j hj)
  exact t.eventually (gt_mem_nhds (by simpa using he))

theorem JetLimit.near {u : ℕ → X → Y} (h : JetLimit r u f) (hu : ∀ n, C (u n)) :
    Near r C f := by
  intro K hK ε he
  by_contra! no
  choose x hx j hj bad using fun n => no (u n) (hu n)
  obtain ⟨a,_,k,hk,ha⟩ := hK.tendsto_subseq hx
  obtain ⟨n,hn⟩ := (close_eventually ha (h k hk.tendsto_atTop _ a ha) he).exists
  exact (bad (k n)).not_gt (hn _ (hj (k n)))

theorem Near.sequence [ProperSpace X] (h : Near r C f) (hf : ContDiff ℝ r f)
    (hC : ∀ g, C g → ContDiff ℝ r g) :
    ∃ u, (∀ n : ℕ, C (u n)) ∧ JetLimit r u f := by
  choose u hu eu using fun n : ℕ => near_balls.mp h n (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨u,hu,fun k hk x a hx => ⟨fun n => hC _ (hu (k n)),hf,?_⟩⟩
  intro j hj
  have B : ∀ᶠ n in atTop, x n ∈ Metric.closedBall (0:X) (k n : ℝ) := by
    have b := hx.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))
    have c := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk).eventually
      (eventually_ge_atTop (‖a‖+1))
    filter_upwards [b,c] with n hn hkn
    simpa only [Metric.mem_closedBall,dist_zero_right] using hn.le.trans hkn
  have T := (Follows7.fixed hx hf).jet j hj
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [B, (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually
    (gt_mem_nhds (half_pos he)), Metric.tendsto_nhds.mp T _ (half_pos he)] with n bn dn tn
  exact (dist_triangle _ (iteratedFDeriv ℝ j f (x n)) _).trans_lt
    ((add_lt_add ((eu (k n) _ bn j hj).trans dn) tn).trans_eq (add_halves ε))

theorem JetLimit.comp {u : ℕ → X → Y} {v : ℕ → Y → Z} {g : Y → Z}
    (hu : JetLimit r u f) (hv : JetLimit r v g) :
    JetLimit r (fun n => v n ∘ u n) (g ∘ f) := by
  intro k hk x a hx
  have h := hu k hk x a hx
  exact h.comp (hv k hk _ _ h.val)

theorem JetLimit.fixed (hf : ContDiff ℝ r f) : JetLimit r (fun _ => f) f :=
  fun _ _ _ _ hx => Follows7.fixed hx hf

theorem Near.compose [ProperSpace X] [ProperSpace Y] {g : Y → Z}
    {B : (Y → Z) → Prop} {A : (X → Z) → Prop}
    (hf : Near r C f) (hg : Near r B g)
    (df : ContDiff ℝ r f) (dg : ContDiff ℝ r g)
    (dc : ∀ u, C u → ContDiff ℝ r u) (db : ∀ v, B v → ContDiff ℝ r v)
    (hc : ∀ u v, C u → B v → A (v ∘ u)) : Near r A (g ∘ f) := by
  obtain ⟨u,hu,lu⟩ := hf.sequence df dc
  obtain ⟨v,hv,lv⟩ := hg.sequence dg db
  exact (lu.comp lv).near fun n => hc _ _ (hu n) (hv n)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ} {F : MapE ι}

theorem necessary_near (hr : 1 ≤ r) (hs : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (df : Diffeo F) (h : Near r (Net false σ) F) : Contact false F := by
  apply necessity (r := r) (σ := σ) (hs.of_le (by exact_mod_cast Nat.succ_le_succ hr)) df
  intro K hK _ ε he
  obtain ⟨g,hg,eg⟩ := h K hK ε he
  refine ⟨g,hg,fun x hx => ⟨?_,?_,eg x hx⟩⟩
  · have d := dist_iteratedFDerivWithin_zero (𝕜 := ℝ) g Set.univ x F Set.univ x
    simpa only [iteratedFDerivWithin_univ] using d.symm.trans_lt (by
      simpa only [iteratedFDerivWithin_univ] using eg x hx 0 (Nat.zero_le _))
  · have d := dist_iteratedFDerivWithin_one (𝕜 := ℝ) (x := x) (y := x) g F
      uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ
    simpa only [fderivWithin_univ] using d.symm.trans_lt (by
      simpa only [iteratedFDerivWithin_univ] using eg x hx 1 hr)
end ContactNN
end
end

/-! # Coordinates.lean -/
section

/-!
# Coordinate tests for compact C^r approximation

Restrict each multilinear derivative to ordered tuples of basis
vectors. The resulting finite table determines the derivative and the
two norms control one another. This argument also handles order zero,
where there is just one tuple, the empty tuple.
-/

noncomputable section
namespace ContactNN

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ} {C : (E → F) → Prop} {f : E → F}

/-- In a proper space it is equivalent to test every bounded set. The
approximating map chosen on its compact closure works on the set itself. -/
theorem near_iff_bounded [ProperSpace E] :
    Near r C f ↔ ∀ K : Set E, Bornology.IsBounded K → ∀ ε : ℝ, 0 < ε →
      ∃ g, C g ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ r →
        dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j f x) < ε := by
  constructor
  · intro h K hK ε he
    obtain ⟨g,hg,err⟩ := h (closure K) hK.isCompact_closure ε he
    exact ⟨g,hg,fun x hx => err x (subset_closure hx)⟩
  · exact fun h K hK => h K hK.isBounded

/-- Approximation of the coordinate derivatives, using a single member
of C for all points, orders and ordered tuples of directions. -/
def CoordinateNear (b : Module.Basis I ℝ E) (r : ℕ) (C : (E → F) → Prop) (f : E → F) : Prop :=
  ∀ K : Set E, Bornology.IsBounded K → ∀ ε : ℝ, 0 < ε →
    ∃ g, C g ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ r → ∀ a : Fin j → I,
      dist (iteratedFDeriv ℝ j g x (b ∘ a)) (iteratedFDeriv ℝ j f x (b ∘ a)) < ε

/-- The linear map collecting a multilinear map's values on basis tuples. -/
def basisTable (b : Module.Basis I ℝ E) (j : ℕ) :
    (E [×j]→L[ℝ] F) →ₗ[ℝ] ((Fin j → I) → F) where
  toFun T a := T (b ∘ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem basisTable_injective (b : Module.Basis I ℝ E) (j : ℕ) :
    Function.Injective (basisTable (F := F) b j) := by
  intro T S h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (ιM := fun _ => I) (fun _ => b)
  exact fun a => congrFun h a

variable [Fintype I] [FiniteDimensional ℝ F]

/-- At fixed order the table is finite dimensional. Injectivity first gives
finite dimensionality of the source, then a bound for the inverse on the
range. The forward bound follows from continuity of a linear map. -/
theorem basisTable_comparison (b : Module.Basis I ℝ E) (j : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T S : E [×j]→L[ℝ] F,
      (dist T S < δ → ∀ a : Fin j → I, dist (T (b ∘ a)) (S (b ∘ a)) < ε) ∧
      ((∀ a : Fin j → I, dist (T (b ∘ a)) (S (b ∘ a)) < δ) → dist T S < ε) := by
  let L := basisTable (F := F) b j
  have hinj : Function.Injective L := basisTable_injective b j
  letI : FiniteDimensional ℝ (E [×j]→L[ℝ] F) := FiniteDimensional.of_injective L hinj
  have hu : UniformContinuous L := L.toContinuousLinearMap.uniformContinuous
  obtain ⟨d,hd,hfwd⟩ := Metric.uniformContinuous_iff.mp hu ε he
  obtain ⟨M,hM,hinv⟩ := L.injective_iff_antilipschitz.mp hinj
  have hm : 0 < (M : ℝ) := NNReal.coe_pos.mpr hM
  have hδ := lt_min hd (div_pos he hm)
  refine ⟨min d (ε/M), hδ, ?_⟩
  intro T S
  constructor
  · intro h
    exact (dist_pi_lt_iff he).mp (hfwd (h.trans_le (min_le_left _ _)))
  · intro h
    have small : dist (L T) (L S) < min d (ε/M) := (dist_pi_lt_iff hδ).mpr h
    apply (hinv.le_mul_dist T S).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hm).mp (small.trans_le (min_le_right _ _))

/-- One tolerance works simultaneously for the finitely many orders. -/
theorem coordinate_comparison (b : Module.Basis I ℝ E) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ r, ∀ T S : E [×j]→L[ℝ] F,
      (dist T S < δ → ∀ a : Fin j → I, dist (T (b ∘ a)) (S (b ∘ a)) < ε) ∧
      ((∀ a : Fin j → I, dist (T (b ∘ a)) (S (b ∘ a)) < δ) → dist T S < ε) := by
  choose d hd htest using fun j => basisTable_comparison (F := F) b j he
  obtain ⟨i,_,hmin⟩ := (Finset.range (r+1)).exists_min_image d
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨d i,hd i,?_⟩
  intro j hj T S
  have hle := hmin j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact ⟨fun h => (htest j T S).1 (h.trans_le hle),
    fun h => (htest j T S).2 (fun a => (h a).trans_le hle)⟩

/-- The operator-norm and bounded-set coordinate formulations are equivalent. -/
theorem near_iff_coordinates [FiniteDimensional ℝ E] (b : Module.Basis I ℝ E) :
    Near r C f ↔ CoordinateNear b r C f := by
  rw [near_iff_bounded]
  constructor
  · intro h K hK ε he
    obtain ⟨δ,hδ,hcomp⟩ := coordinate_comparison (F := F) b r he
    obtain ⟨g,hg,err⟩ := h K hK δ hδ
    exact ⟨g,hg,fun x hx j hj => (hcomp j hj _ _).1 (err x hx j hj)⟩
  · intro h K hK ε he
    obtain ⟨δ,hδ,hcomp⟩ := coordinate_comparison (F := F) b r he
    obtain ⟨g,hg,err⟩ := h K hK δ hδ
    exact ⟨g,hg,fun x hx j hj => (hcomp j hj _ _).2 (err x hx j hj)⟩

/-- The phase-space specialization used by the approximation theorem. -/
theorem near_iff_phase_coordinates {ι : Type} [Fintype ι]
    {D : MapE ι → Prop} {g : MapE ι} (b : Module.Basis I ℝ (Phase ι)) :
    Near r D g ↔ CoordinateNear b r D g :=
  near_iff_coordinates b


/-- Recursively take directional derivatives along the chosen coordinate
vectors. The first entry of the tuple specifies the outermost derivative. -/
def orderedPartial (b : Module.Basis I ℝ E) (f : E → F) :
    (j : ℕ) → (Fin j → I) → E → F
  | 0, _, x => f x
  | j+1, a, x => fderiv ℝ (orderedPartial b f j (Fin.tail a)) x (b (a 0))

/-- Evaluating the Fréchet derivative on basis vectors really does give
the recursively defined coordinate derivatives for C^j maps. -/
theorem orderedPartial_eq (b : Module.Basis I ℝ E) {j : ℕ} (hf : ContDiff ℝ j f)
    (a : Fin j → I) :
    orderedPartial b f j a = fun x => iteratedFDeriv ℝ j f x (b ∘ a) := by
  induction j with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_apply]
    rfl
  | succ j ih =>
    have hlt : (j : WithTop ℕ∞) < ((j+1 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_lt.mpr (Nat.lt_succ_self j)
    let L := basisTable (F := F) b j
    letI : FiniteDimensional ℝ (E [×j]→L[ℝ] F) :=
      FiniteDimensional.of_injective L (basisTable_injective b j)
    let ev : (E [×j]→L[ℝ] F) →L[ℝ] F :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => F)
        (Fin.tail a)).comp L.toContinuousLinearMap
    funext x
    have d := ev.hasFDerivAt.comp x ((hf.differentiable_iteratedFDeriv hlt) x).hasFDerivAt
    rw [orderedPartial, ih (hf.of_le hlt.le) (Fin.tail a), iteratedFDeriv_succ_apply_left]
    exact congrArg (fun T : E →L[ℝ] F => T (b (a 0))) d.fderiv

/-- Coordinate characterization entirely in terms of repeated first
derivatives, when the target and the approximating maps are C^r. -/
theorem near_iff_orderedPartials [FiniteDimensional ℝ E] (b : Module.Basis I ℝ E)
    (hf : ContDiff ℝ r f) (hC : ∀ g, C g → ContDiff ℝ r g) :
    Near r C f ↔ ∀ K : Set E, Bornology.IsBounded K → ∀ ε : ℝ, 0 < ε →
      ∃ g, C g ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ r → ∀ a : Fin j → I,
        dist (orderedPartial b g j a x) (orderedPartial b f j a x) < ε := by
  rw [near_iff_coordinates b]
  constructor
  · intro h K hK ε he
    obtain ⟨g,hg,err⟩ := h K hK ε he
    refine ⟨g,hg,?_⟩
    intro x hx j hj a
    rw [orderedPartial_eq b ((hC g hg).of_le (Nat.cast_le.mpr hj)),
      orderedPartial_eq b (hf.of_le (Nat.cast_le.mpr hj))]
    exact err x hx j hj a
  · intro h K hK ε he
    obtain ⟨g,hg,err⟩ := h K hK ε he
    refine ⟨g,hg,?_⟩
    intro x hx j hj a
    have small := err x hx j hj a
    rw [orderedPartial_eq b ((hC g hg).of_le (Nat.cast_le.mpr hj)),
      orderedPartial_eq b (hf.of_le (Nat.cast_le.mpr hj))] at small
    exact small

/-- The standard x, y and z directions in contact phase space. -/
def phaseBasis (ι : Type) [Fintype ι] : Module.Basis (ι ⊕ ι ⊕ Unit) ℝ (Phase ι) :=
  (Pi.basisFun ℝ ι).prod ((Pi.basisFun ℝ ι).prod (Module.Basis.singleton Unit ℝ))

theorem phaseBasis_x {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    phaseBasis ι (.inl i) = (Pi.single i 1,0,0) := by
  simp [phaseBasis,Module.Basis.prod_apply,Pi.basisFun_apply]
  rfl

theorem phaseBasis_y {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    phaseBasis ι (.inr (.inl i)) = (0,Pi.single i 1,0) := by
  simp [phaseBasis,Module.Basis.prod_apply,Pi.basisFun_apply]

theorem phaseBasis_z (ι : Type) [Fintype ι] :
    phaseBasis ι (.inr (.inr ())) = (0,0,1) := by
  simp [phaseBasis,Module.Basis.prod_apply]

theorem near_iff_standard_coordinates {ι : Type} [Fintype ι]
    {D : MapE ι → Prop} {g : MapE ι} :
    Near r D g ↔ CoordinateNear (phaseBasis ι) r D g :=
  near_iff_coordinates (phaseBasis ι)

/-- In standard phase coordinates one can test repeated x, y and z
derivatives directly on bounded sets. -/
theorem near_iff_standard_partials {ι : Type} [Fintype ι]
    {D : MapE ι → Prop} {g : MapE ι}
    (hg : ContDiff ℝ r g) (hD : ∀ u, D u → ContDiff ℝ r u) :
    Near r D g ↔ ∀ K : Set (Phase ι), Bornology.IsBounded K → ∀ ε : ℝ, 0 < ε →
      ∃ u, D u ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ r → ∀ a : Fin j → ι ⊕ ι ⊕ Unit,
        dist (orderedPartial (phaseBasis ι) u j a x)
          (orderedPartial (phaseBasis ι) g j a x) < ε :=
  near_iff_orderedPartials (phaseBasis ι) hg hD

end ContactNN
end
end

/-! # Density.lean -/
section

/-!
# Exponential sums with derivatives

The normalized smooth bump `φ.normed μ` from Mathlib plays the role of ρδ.
It has mass one and compact support. We can take all derivatives of the
same kernel. 
The two smoothing estimates are formulated below with tolerances.
The compact set L may depend on the kernel and the finite derivative order.
The real Stone–Weierstrass theorem used in `uniform` is proved in Mathlib.
-/

noncomputable section
open scoped ContDiff
namespace ContNN.Density
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def sums (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ (Set.range (fun ℓ : E →L[ℝ] ℝ => fun x => Real.exp (ℓ x)))

lemma exp_mem (ℓ : E →L[ℝ] ℝ) : (fun x => Real.exp (ℓ x)) ∈ sums E :=
  Submodule.subset_span ⟨ℓ, rfl⟩

lemma mul_mem {P Q : E → ℝ} (hP : P ∈ sums E) (hQ : Q ∈ sums E) :
    P * Q ∈ sums E := by
  unfold sums at hP hQ
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    simpa [Real.exp_add, ← Pi.mul_def] using exp_mem (a+b)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy =>
    rw [add_mul]
    exact (sums E).add_mem hx hy
  | add_right x y z _ _ _ hy hz =>
    rw [mul_add]
    exact (sums E).add_mem hy hz
  | smul_left a x y _ _ h =>
    rw [smul_mul_assoc]
    exact (sums E).smul_mem a h
  | smul_right a x y _ _ h =>
    rw [mul_smul_comm]
    exact (sums E).smul_mem a h

def algebraOfSums (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ C(E, ℝ) where
  carrier := {f | (f : E → ℝ) ∈ sums E}
  mul_mem' := fun ha hb => mul_mem ha hb
  one_mem' := by
    change (1 : E → ℝ) ∈ sums E
    simpa using exp_mem (0 : E →L[ℝ] ℝ)
  add_mem' := fun hx hy => (sums E).add_mem hx hy
  zero_mem' := (sums E).zero_mem
  algebraMap_mem' a := by
    have h : (1 : E → ℝ) ∈ sums E := by simpa using exp_mem (0 : E →L[ℝ] ℝ)
    change ((algebraMap ℝ C(E, ℝ) a) : E → ℝ) ∈ sums E
    convert (sums E).smul_mem a h using 1
    funext x
    change a = a * 1
    exact (mul_one a).symm

variable [FiniteDimensional ℝ E]

lemma separates : (algebraOfSums E).SeparatesPoints := by
  intro x y hxy
  let B := Module.finBasis ℝ E
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ B.repr y i := by
    by_contra! h
    exact hxy (B.repr.injective (DFunLike.ext _ _ h))
  let ℓ := (B.coord i).toContinuousLinearMap
  refine ⟨_, ⟨⟨_, ℓ.continuous.rexp⟩, exp_mem ℓ, rfl⟩, ?_⟩
  exact fun h => hi (Real.exp_injective h)

/-- Uniform approximation by the real Stone–Weierstrass theorem. -/
theorem uniform {f : E → ℝ} (hf : Continuous f) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P ∈ sums E, ∀ x ∈ K, ‖P x - f x‖ < ε := by
  obtain ⟨g,hg,Hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨f,hf⟩ hK hε
  exact ⟨g, hg, Hg⟩

open MeasureTheory Metric ContinuousLinearMap
open scoped Convolution Topology

section Smoothing
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {f : E → F} {g : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
lemma dist_zero (f g : E → F) (x : E) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, dist_eq_norm,
    ← map_sub, LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
lemma dist_succ (f g : E → F) (j : ℕ) (x : E) :
    dist (iteratedFDeriv ℝ (j+1) f x) (iteratedFDeriv ℝ (j+1) g x) =
    dist (iteratedFDeriv ℝ j (fderiv ℝ f) x) (iteratedFDeriv ℝ j (fderiv ℝ g) x) := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.isometry.dist_eq _ _

omit [CompleteSpace F] in
lemma deriv_convolution (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : Continuous g) :
    fderiv ℝ (g ⋆[lsmul ℝ ℝ, μ] f) = g ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f := by
  funext x
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (hg.locallyIntegrable (μ := μ)) (hf.of_le (by simp)) x).fderiv

/-- Move derivatives to the smooth compactly supported target function.
Uniform continuity on a compact set controls all sufficiently small kernels. -/
lemma approxOrder {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ δ > (0 : ℝ), ∀ φ : ContDiffBump (0 : E), φ.rOut < δ → ∀ x ∈ K,
    dist (iteratedFDeriv ℝ j (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x)
      (iteratedFDeriv ℝ j f x) < ε := by
  induction j generalizing F with
  | zero =>
    obtain ⟨δ,hδ,H⟩ := Metric.mem_uniformity_dist.mp (hK.uniformContinuousAt_of_continuousAt f
      (fun _ _ => hf.continuous.continuousAt) (Metric.dist_mem_uniformity (half_pos hε)))
    refine ⟨δ, hδ, fun φ hφ x hx => ?_⟩
    rw [dist_zero]
    refine lt_of_le_of_lt
      (ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable ?_)
      (half_lt_self hε)
    intro y hy
    rw [dist_comm]
    exact (show dist (f x) (f y) < ε / 2 from
      H (show dist x y < δ by rw [dist_comm]; exact lt_trans (mem_ball.mp hy) hφ) hx).le
  | succ j ih =>
    obtain ⟨δ,hδ,H⟩ := ih (F := E →L[ℝ] F) (f := fderiv ℝ f) (hf.fderiv_right (by simp)) (hc.fderiv ℝ)
    refine ⟨δ,hδ,fun φ hφ x hx => ?_⟩
    rw [dist_succ, deriv_convolution μ hf hc φ.continuous_normed]
    exact H φ hφ x hx

/-- Move derivatives to a fixed smooth compactly supported kernel.
The order-zero bound uses the L¹ norm of that kernel. -/
lemma transferOrder {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ L : Set E, IsCompact L ∧ ∃ δ > (0 : ℝ), ∀ g h : E → ℝ, Continuous g → Continuous h →
    (∀ y ∈ L, ‖g y - h y‖ < δ) → ∀ x ∈ K,
    dist (iteratedFDeriv ℝ j (g ⋆[lsmul ℝ ℝ, μ] f) x)
      (iteratedFDeriv ℝ j (h ⋆[lsmul ℝ ℝ, μ] f) x) < ε := by
  induction j generalizing F with
  | zero =>
    let L := (fun p : E × E => p.1 - p.2) '' (K ×ˢ tsupport f)
    have hL : IsCompact L := (hK.prod hc.isCompact).image (continuous_fst.sub continuous_snd)
    let M := ∫ y, ‖f y‖ ∂μ
    have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
    let δ := ε / (M+1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨L,hL,δ,hδ,fun g h hg hh hclose x hx => ?_⟩
    have integ (a : E → ℝ) (ha : Continuous a) : Integrable (fun y => a (x-y) • f y) μ :=
      (hc.convolutionExists_right (lsmul ℝ ℝ) (ha.locallyIntegrable (μ := μ))
        hf.continuous x).integrable_swap
    rw [dist_zero, dist_eq_norm, convolution_lsmul_swap, convolution_lsmul_swap,
      ← integral_sub (integ _ hg) (integ _ hh)]
    have hi : Integrable (fun y => δ * ‖f y‖) μ :=
      ((hf.continuous.integrable_of_hasCompactSupport hc).norm.const_mul δ)
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi ?_) ?_
    · apply Filter.Eventually.of_forall
      intro y
      rw [← sub_smul, norm_smul]
      by_cases hy : f y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_right
        (hclose _ ⟨(x,y),⟨hx,subset_tsupport f hy⟩,rfl⟩).le (norm_nonneg _)
    · rw [integral_const_mul]
      change δ * M < ε
      calc
        δ * M < δ * (M+1) := mul_lt_mul_of_pos_left (lt_add_one M) hδ
        _ = ε := div_mul_cancel₀ ε (by positivity)
  | succ j ih =>
    obtain ⟨L,hL,δ,hδ,H⟩ := ih (F := E →L[ℝ] F) (f := fderiv ℝ f)
      (hf.fderiv_right (by simp)) (hc.fderiv ℝ)
    refine ⟨L,hL,δ,hδ,fun g h hg hh hclose x hx => ?_⟩
    rw [dist_succ, deriv_convolution μ hf hc hg, deriv_convolution μ hf hc hh]
    exact H g h hg hh hclose x hx

/-- A single support radius suffices for every derivative through order k. -/
lemma approxAll {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ δ > (0 : ℝ), ∀ φ : ContDiffBump (0 : E), φ.rOut < δ → ∀ x ∈ K,
    ∀ j : ℕ, j ≤ k → dist (iteratedFDeriv ℝ j (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x)
      (iteratedFDeriv ℝ j f x) < ε := by
  induction k with
  | zero =>
    obtain ⟨δ,hδ,H⟩ := approxOrder μ hK hε 0 hf hc
    refine ⟨δ,hδ,fun φ hφ x hx j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact H φ hφ x hx
  | succ k ih =>
    obtain ⟨t,ht,H⟩ := ih
    obtain ⟨u,hu,U⟩ := approxOrder μ hK hε (k+1) hf hc
    refine ⟨min t u, lt_min ht hu, fun φ hφ x hx j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact U φ (lt_min_iff.mp hφ).2 x hx
    · exact H φ (lt_min_iff.mp hφ).1 x hx j (Nat.le_of_lt_succ hj)

/-- For a fixed smooth kernel the needed tolerance on the input is uniform through order k. -/
lemma transferAll {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ L : Set E, IsCompact L ∧ ∃ δ > (0 : ℝ), ∀ g h : E → ℝ, Continuous g → Continuous h →
    (∀ y ∈ L, ‖g y - h y‖ < δ) → ∀ x ∈ K, ∀ j : ℕ, j ≤ k →
    dist (iteratedFDeriv ℝ j (g ⋆[lsmul ℝ ℝ, μ] f) x)
      (iteratedFDeriv ℝ j (h ⋆[lsmul ℝ ℝ, μ] f) x) < ε := by
  induction k with
  | zero =>
    obtain ⟨L,hL,δ,hδ,H⟩ := transferOrder μ hK hε 0 hf hc
    refine ⟨L,hL,δ,hδ,fun g h hg hh hgh x hx j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact H g h hg hh hgh x hx
  | succ k ih =>
    obtain ⟨L,hL,t,ht,H⟩ := ih
    obtain ⟨R,hR,u,hu,U⟩ := transferOrder μ hK hε (k+1) hf hc
    refine ⟨L ∪ R,hL.union hR,min t u, lt_min ht hu, fun g h hg hh hgh x hx j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact U g h hg hh (fun y hy => (lt_min_iff.mp (hgh y (Or.inr hy))).2) x hx
    · exact H g h hg hh (fun y hy => (lt_min_iff.mp (hgh y (Or.inl hy))).1)
        x hx j (Nat.le_of_lt_succ hj)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sums_smooth {P : E → ℝ} (hP : P ∈ sums E) : ContDiff ℝ ∞ P := by
  unfold sums at hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact a.contDiff.exp
  | zero => exact contDiff_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul a p _ hp => exact contDiff_const.smul hp

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma exp_convolution (a : E →L[ℝ] ℝ) (g : E → ℝ) :
    g ⋆[lsmul ℝ ℝ, μ] (fun x => Real.exp (a x)) =
    (∫ y, g y * Real.exp (-a y) ∂μ) • (fun x => Real.exp (a x)) := by
  funext x
  rw [convolution_lsmul, Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [smul_eq_mul, map_sub, sub_eq_neg_add, Real.exp_add, mul_assoc]

/-- Convolution preserves the span because each exponential is an eigenfunction. -/
lemma sums_convolution (hg : Continuous g) (hc : HasCompactSupport g)
    {P : E → ℝ} (hP : P ∈ sums E) : g ⋆[lsmul ℝ ℝ, μ] P ∈ sums E := by
  unfold sums at hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    rw [exp_convolution]
    exact (sums E).smul_mem _ (exp_mem a)
  | zero => rw [convolution_zero]; exact (sums E).zero_mem
  | add p q hp hq H G =>
    have hex (P : E → ℝ) (h : P ∈ sums E) : ConvolutionExists g P (lsmul ℝ ℝ) μ :=
      hc.convolutionExists_left _ hg (sums_smooth h).continuous.locallyIntegrable
    rw [(hex p hp).distrib_add (hex q hq)]
    exact (sums E).add_mem H G
  | smul a p _ hp =>
    rw [convolution_smul]
    exact (sums E).smul_mem a hp

lemma convolution_comm (g h : E → ℝ) :
    g ⋆[lsmul ℝ ℝ, μ] h = h ⋆[lsmul ℝ ℝ, μ] g := by
  funext x
  rw [convolution_lsmul, convolution_lsmul_swap (f := h)]
  simp only [smul_eq_mul, mul_comm]

include μ in
theorem smoothCompact (k : ℕ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ sums E, ∀ x ∈ K, ∀ j : ℕ, j ≤ k →
    dist (iteratedFDeriv ℝ j P x) (iteratedFDeriv ℝ j g x) < ε := by
  obtain ⟨t,ht,H⟩ := approxAll μ hK (half_pos hε) k hg hc
  let φ : ContDiffBump (0 : E) := ⟨t/2/2,t/2,half_pos (half_pos ht),half_lt_self (half_pos ht)⟩
  have hs : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hsc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  obtain ⟨L,hL,u,hu,U⟩ := transferAll μ hK (half_pos hε) k hs hsc
  obtain ⟨P,hP,Hg⟩ := uniform hg.continuous hL hu
  refine ⟨_, sums_convolution μ hs.continuous hsc hP, fun x hx j hj => ?_⟩
  have h₁ := U P g (sums_smooth hP).continuous hg.continuous Hg x hx j hj
  rw [convolution_comm μ P, convolution_comm μ g] at h₁
  have h₂ := H φ (half_lt_self ht) x hx j hj
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by simpa only [add_halves] using add_lt_add h₁ h₂)

end Smoothing

/-- One finite real exponential sum works at *all* orders up to k.
We cut off away from K, allowing both placements of the derivative in the
convolution to use Mathlib's compact-support differentiation rule. -/
theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ P ∈ sums E,
    ∀ x ∈ K, ∀ j : ℕ, j ≤ k →
    dist (iteratedFDeriv ℝ j P x) (iteratedFDeriv ℝ j f x) < ε := by
  intro K hK ε hε
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨r,hr,hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨r,r+1,hr,lt_add_one _⟩
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  obtain ⟨P,hP,H⟩ := smoothCompact Measure.addHaar k (hχ.mul hf) χ.hasCompactSupport.mul_right hK hε
  refine ⟨P,hP,fun x hx j hj => ?_⟩
  have he : (χ : E → ℝ) * f =ᶠ[𝓝 x] f := by
    simpa using (χ.eventuallyEq_one_of_mem_ball (hR hx)).mul (Filter.EventuallyEq.rfl (f := f))
  rw [← (he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact H x hx j hj

end ContNN.Density
end
end

/-! # Span.lean -/
section

/-! # Density of model Hamiltonians.
The two density arguments are separated so that the choice of the parameter
w in the second one does not have to stay bounded.
-/

noncomputable section
namespace ContactNN
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem sm_k {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ k f := h.of_le (WithTop.coe_le_coe.mpr le_top)

theorem along_parameter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ℝ → E → F} (h : ContDiff ℝ ∞ (Function.uncurry P))
    {C : (E → F) → Prop} (hp : ∀ t : ℝ, 0 < t → Near k C (P t)) : Near k C (P 0) := by
  let d := fun n : ℕ => 1 / (n+1 : ℝ)
  have hP (t : ℝ) : ContDiff ℝ ∞ (P t) := h.comp (contDiff_const.prodMk contDiff_id)
  have lim : JetLimit k (fun n => P (d n)) (P 0) := by
    intro l hl x a ha
    refine ⟨fun n => sm_k (hP _) k, sm_k (hP _) k,fun j _ => ?_⟩
    have hs := smooth_spatial_n (B := P) j (z := (0,a)) h.contDiffAt
    exact hs.continuousAt.tendsto.comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hl).prodMk_nhds ha)
  exact (lim.near (C := Near k C) (fun n => hp _ (by unfold d; positivity))).trans
    (fun _ hg => hg)

/-- A convenient formulation of exponential density. -/
def Exps (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ (Set.range fun ℓ : E →L[ℝ] ℝ => fun x => Real.exp (ℓ x))

def ExpDense (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f → Near k (· ∈ Exps E) f

theorem exp_reg {p : E → ℝ} (hp : p ∈ Exps E) : ContDiff ℝ ∞ p := by
  unfold Exps at hp
  induction hp using Submodule.span_induction with
  | mem f h => obtain ⟨ℓ,rfl⟩ := h; exact ℓ.contDiff.exp
  | zero => exact contDiff_const
  | add _ _ _ _ h g => exact h.add g
  | smul a _ _ h => exact contDiff_const.smul h

variable {ι : Type} [Fintype ι]

def Y (w : Vec ι) (p : Phase ι) := Real.exp (pairing w p.1) • (p.2.1 + p.2.2 • w)
def chartW (w : Vec ι) (p : Phase ι) : Horiz9 ι := (p.1,Y w p)
def model (w v b : Vec ι) (a : ℝ) : Ham ι := fun p =>
  Real.exp (pairing (v-w) p.1 + a * pairing v b * pairing b (Y w p))

def Models (ι : Type) [Fintype ι] : Set (Ham ι) :=
  {f | ∃ w v b a, f = model w v b a}
def Hspan (ι : Type) [Fintype ι] := Submodule.span ℝ (Models ι)
def InS (k : ℕ) (f : Ham ι) := Near k (· ∈ Hspan ι) f

theorem dot_sm {u v : E → Vec ι} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => pairing (u x) (v x)) :=
  ContDiff.sum fun i _ => (contDiff_pi.mp hu i).mul (contDiff_pi.mp hv i)

theorem y_sm (w : Vec ι) : ContDiff ℝ ∞ (Y w) :=
  (dot_sm contDiff_const contDiff_fst).exp.smul
    (contDiff_snd.fst.add (contDiff_snd.snd.smul contDiff_const))

theorem model_sm (w v b : Vec ι) (a : ℝ) : ContDiff ℝ ∞ (model w v b a) :=
  ((dot_sm contDiff_const contDiff_fst).add
    (contDiff_const.mul (dot_sm contDiff_const (y_sm w)))).exp

theorem span_sm {f : Ham ι} (hf : f ∈ Hspan ι) : ContDiff ℝ ∞ f := by
  unfold Hspan at hf
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨w,v,b,a,rfl⟩ := h; exact model_sm w v b a
  | zero => exact contDiff_const
  | add _ _ _ _ h g => exact h.add g
  | smul a _ _ h => exact contDiff_const.smul h

theorem extend_exp [FiniteDimensional ℝ E] (hd : ExpDense E k)
    {q : Phase ι → E} (hq : ContDiff ℝ ∞ q)
    (hm : ∀ ℓ : E →L[ℝ] ℝ, InS k (fun p => Real.exp (ℓ (q p))))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : InS k (f ∘ q) := by
  have dense (g : E → ℝ) (hg : g ∈ Exps E) : InS k (g ∘ q) := by
    unfold Exps at hg
    induction hg using Submodule.span_induction with
    | mem g h => obtain ⟨ℓ,rfl⟩ := h; exact hm ℓ
    | zero => exact Near.of_mem (Hspan ι).zero_mem
    | add u v hu hv ih jh =>
      obtain ⟨a,ha,la⟩ := Near.sequence ih (sm_k ((exp_reg hu).comp hq) k)
        (fun _ h => sm_k (span_sm h) k)
      obtain ⟨b,hb,lb⟩ := Near.sequence jh (sm_k ((exp_reg hv).comp hq) k)
        (fun _ h => sm_k (span_sm h) k)
      have l : JetLimit k (fun n => a n + b n) ((u+v) ∘ q) :=
        fun i hi x p hx => (la i hi x p hx).add (lb i hi x p hx)
      exact l.near fun n => (Hspan ι).add_mem (ha n) (hb n)
    | smul c u hu ih =>
      obtain ⟨a,ha,la⟩ := Near.sequence ih (sm_k ((exp_reg hu).comp hq) k)
        (fun _ h => sm_k (span_sm h) k)
      have l : JetLimit k (fun n => c • a n) ((c • u) ∘ q) :=
        fun i hi x p hx => (la i hi x p hx).post
          (show ContDiff ℝ k (fun z : ℝ => c • z) from contDiff_const.smul contDiff_id)
      exact l.near fun n => (Hspan ι).smul_mem c (ha n)
  obtain ⟨a,ha,la⟩ := (hd f hf).sequence (sm_k hf k) (fun _ h => sm_k (exp_reg h) k)
  exact (((JetLimit.fixed (sm_k hq k)).comp la).near
    (C := InS k) (fun n => dense _ (ha n))).trans fun _ h => h

theorem dot_addL (u w d : Vec ι) : pairing (u+w) d = pairing u d + pairing w d := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

theorem dot_smulL (t : ℝ) (u d : Vec ι) : pairing (t • u) d = t * pairing u d := by
  simp [pairing,mul_assoc,Finset.mul_sum]

theorem dot_pos {d : Vec ι} (hd : d ≠ 0) : 0 < pairing d d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (d j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem model_mem (k : ℕ) (w v b : Vec ι) (a : ℝ) : InS k (model w v b a) :=
  Near.of_mem (Submodule.subset_span (s := Models ι) ⟨w,v,b,a,rfl⟩)

theorem chart_exp (k : ℕ) (w u d : Vec ι) :
    InS k (fun p => Real.exp (pairing u p.1 + pairing d (Y w p))) := by
  by_cases hd : d = 0
  · subst d
    have a := model_mem k w (u+w) 0 0
    unfold model at a
    simpa [pairing] using a
  have good (v : Vec ι) (hv : pairing (v+w) d ≠ 0) :
      InS k (fun p => Real.exp (pairing v p.1 + pairing d (Y w p))) := by
    have a := model_mem k w (v+w) d (pairing (v+w) d)⁻¹
    unfold model at a
    simpa only [add_sub_cancel_right,inv_mul_cancel₀ hv,one_mul] using a
  by_cases h : pairing (u+w) d = 0
  · let P := fun (t : ℝ) (p : Phase ι) => Real.exp (pairing (u+t • d) p.1 + pairing d (Y w p))
    have sm : ContDiff ℝ ∞ (Function.uncurry P) :=
      ((dot_sm (contDiff_const.add (contDiff_fst.smul contDiff_const)) contDiff_snd.fst).add
        (dot_sm contDiff_const ((y_sm w).comp contDiff_snd))).exp
    have a : InS k (P 0) := by
      apply along_parameter sm
      intro t ht
      apply good
      rw [add_right_comm,dot_addL,h,zero_add,dot_smulL]
      exact ne_of_gt (mul_pos ht (dot_pos hd))
    simpa [P] using a
  exact good u h

theorem represent [DecidableEq ι] (ℓ : Vec ι →L[ℝ] ℝ) :
    ∃ u : Vec ι, ∀ x, ℓ x = pairing u x := by
  refine ⟨fun i => ℓ (Pi.single i 1),fun x => ?_⟩
  conv => lhs; rw [← Finset.univ_sum_single x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Pi.single i (x i) : Vec ι) = x i • (Pi.single i 1 : Vec ι) by
    rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

theorem chart_dense (hd : ExpDense (Horiz9 ι) k) (w : Vec ι)
    {f : Horiz9 ι → ℝ} (hf : ContDiff ℝ ∞ f) : InS k (f ∘ chartW w) := by
  classical
  refine extend_exp (q := chartW w) hd (contDiff_fst.prodMk (y_sm w)) ?_ hf
  intro ℓ
  obtain ⟨u,hu⟩ := represent (ℓ.comp (ContinuousLinearMap.inl ℝ _ _))
  obtain ⟨d,hD⟩ := represent (ℓ.comp (ContinuousLinearMap.inr ℝ _ _))
  have eq : ∀ p : Phase ι, ℓ (chartW w p) = pairing u p.1 + pairing d (Y w p) := by
    intro p
    rw [← hu,← hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add]
    simp [chartW,Prod.mk_add_mk]
  simp_rw [eq]
  exact chart_exp k w u d

theorem dot_flip (a b : Vec ι) : pairing a b = pairing b a := by simp [pairing,mul_comm]

theorem all_exp [Nonempty ι] (hd : ExpDense (Horiz9 ι) k) (u d : Vec ι) (s : ℝ) :
    InS k (fun p => Real.exp (pairing u p.1 + (pairing d p.2.1 + s * p.2.2))) := by
  have good (e : Vec ι) (he : e ≠ 0) :
      InS k (fun p => Real.exp (pairing u p.1 + (pairing e p.2.1 + s * p.2.2))) := by
    let w := (s / pairing e e) • e
    have we : pairing w e = s := by
      unfold w; rw [dot_smulL,div_mul_cancel₀ _ (dot_pos he).ne']
    let f : Horiz9 ι → ℝ := fun p =>
      Real.exp (pairing u p.1 + Real.exp (-pairing w p.1) * pairing e p.2)
    have sm : ContDiff ℝ ∞ f := ((dot_sm contDiff_const contDiff_fst).add
      ((dot_sm contDiff_const contDiff_fst).neg.exp.mul (dot_sm contDiff_const contDiff_snd))).exp
    have eq : f ∘ chartW w = fun p =>
        Real.exp (pairing u p.1 + (pairing e p.2.1 + s * p.2.2)) := by
      funext p
      change Real.exp (pairing u p.1 + Real.exp (-pairing w p.1) * pairing e (Y w p)) = _
      unfold Y
      rw [dot_flip e,dot_smulL (Real.exp _) _ e,← mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',
        one_mul,dot_addL _ _ e,dot_smulL p.2.2 w e,we,dot_flip p.2.1,mul_comm p.2.2]
    rw [← eq]
    exact chart_dense hd w sm
  by_cases h : d = 0
  · subst d
    let e : Vec ι := fun _ => 1
    have he : e ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary ι))
    let P := fun (t : ℝ) (p : Phase ι) =>
      Real.exp (pairing u p.1 + (pairing (t • e) p.2.1 + s * p.2.2))
    have sm : ContDiff ℝ ∞ (Function.uncurry P) :=
      ((dot_sm contDiff_const contDiff_snd.fst).add
        ((dot_sm (contDiff_fst.smul contDiff_const) contDiff_snd.snd.fst).add
          (contDiff_const.mul contDiff_snd.snd.snd))).exp
    have a : InS k (P 0) := along_parameter sm fun t ht => good _ (smul_ne_zero ht.ne' he)
    simpa [P] using a
  exact good d h

theorem span_dense_of_exp [Nonempty ι] (hh : ExpDense (Horiz9 ι) k)
    (he : ExpDense (Phase ι) k) {H : Ham ι} (hH : ContDiff ℝ ∞ H) : InS k H := by
  classical
  refine extend_exp (q := id) he contDiff_id ?_ hH
  intro ℓ
  let L := ℓ.comp (ContinuousLinearMap.inr ℝ (Vec ι) (Vec ι × ℝ))
  obtain ⟨u,hu⟩ := represent (ℓ.comp (ContinuousLinearMap.inl ℝ _ _))
  obtain ⟨d,hd⟩ := represent (L.comp (ContinuousLinearMap.inl ℝ _ _))
  have eq (p : Phase ι) : ℓ (id p) =
      pairing u p.1 + (pairing d p.2.1 + ℓ reeb * p.2.2) := by
    rw [← hu,← hd,mul_comm (ℓ reeb),← smul_eq_mul,← map_smul]
    unfold L
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,← map_add,← map_add]
    simp [reeb,Prod.mk_add_mk,Prod.smul_mk]
  simp_rw [eq]
  exact all_exp hh u d (ℓ reeb)
end ContactNN
end
end

/-! # Words.lean -/
section

/-! # The model group Γ, parametrized by potentials. -/
noncomputable section
namespace ContactNN
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def D (w : Vec ι) : MapE ι := affine (pairing w) 0
def Q (b : Vec ι) (a : ℝ) : MapE ι := liftMap true 0 (fun y => (-a/2) * pairing b y ^ 2)
def R (h : ℝ) : MapE ι := liftMap true 0 (fun _ => h)

inductive Gamma : MapE ι → Prop
  | D (w : Vec ι) : Gamma (ContactNN.D w)
  | Q (b : Vec ι) (a : ℝ) : Gamma (ContactNN.Q b a)
  | R (h : ℝ) : Gamma (ContactNN.R h)
  | id : Gamma id
  | comp {G F} : Gamma G → Gamma F → Gamma (G ∘ F)
end ContactNN
end
end

/-! # Neural.lean -/
section

/-!
# ContNN, Proposition on one conjugated translation

The one-variable finite differences converge through every requested derivative,
uniformly on each closed ball. We use joint continuity for the higher derivatives
and the mean value theorem for the lower ones. The two summands of the second
difference are combined before taking limits.
-/

noncomputable section
open Filter Topology
namespace ContNN.Neural

/-- Uniform convergence of the jth derivative on every bounded interval. -/
def AtOrder (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (j : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d in 𝓝[≠] (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : ℝ) R,
      ‖iteratedDeriv j (F d) x - iteratedDeriv j f x‖ < ε

private lemma extend {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {j : ℕ}
    (G : ℝ × ℝ → ℝ) (hG : Continuous G)
    (hd : ∀ d, d ≠ 0 → ∀ x, iteratedDeriv j (F d) x = G (d,x))
    (h0 : ∀ x, iteratedDeriv j f x = G (0,x)) : AtOrder F f j := by
  intro R _ ε hε
  have key : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : ℝ) R,
      ‖G (d,x) - G (0,x)‖ < ε := by
    apply (isCompact_closedBall (0 : ℝ) R).eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : ℝ × ℝ => ‖G z - G (0,z.2)‖) :=
      (hG.sub (hG.comp (continuous_const.prodMk continuous_snd))).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hz : ∀ᶠ d in 𝓝[≠] (0 : ℝ), d ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hz, key.filter_mono nhdsWithin_le_nhds] with d hd' hb
  intro x hx
  rw [hd d hd' x, h0 x]
  exact hb x hx

private lemma descend {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {j : ℕ}
    (hF : ∀ d, Differentiable ℝ (iteratedDeriv j (F d)))
    (hf : Differentiable ℝ (iteratedDeriv j f))
    (h0 : ∀ d, iteratedDeriv j (F d) 0 = iteratedDeriv j f 0)
    (h : AtOrder F f (j+1)) : AtOrder F f j := by
  intro R hR ε hε
  filter_upwards [h R hR (ε / 2 / R) (div_pos (half_pos hε) hR)] with d hb
  intro x hx
  let g := iteratedDeriv j (F d) - iteratedDeriv j f
  have hg (y : ℝ) : DifferentiableAt ℝ g y := (hF d y).sub (hf y)
  have bound (y : ℝ) (hy : y ∈ Metric.closedBall (0 : ℝ) R) : ‖deriv g y‖ ≤ ε / 2 / R := by
    unfold g
    rw [deriv_sub (hF d y) (hf y), ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    exact (hb y hy).le
  have hle := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hg y) bound (Metric.mem_closedBall_self hR.le) hx
  have gz : g 0 = 0 := sub_eq_zero.mpr (h0 d)
  rw [gz, sub_zero, sub_zero] at hle
  have hb' := hle.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
    (div_pos (half_pos hε) hR).le)
  rw [div_mul_cancel₀ (ε / 2) hR.ne'] at hb'
  exact hb'.trans_lt (half_lt_self hε)

def piece (σ : ℝ → ℝ) (c d a : ℝ) : ℝ → ℝ :=
  fun t => -(a * σ c) + a * σ (c + d * t)

def linear (σ : ℝ → ℝ) (c d : ℝ) := piece σ c d (d * deriv σ c)⁻¹

def square (σ : ℝ → ℝ) (c d : ℝ) :=
  let a := (d^2 * iteratedDeriv 2 σ c)⁻¹
  piece σ c d a + piece σ c (-d) a

variable {σ : ℝ → ℝ} {k : ℕ}

theorem piece_regular (hσ : ContDiff ℝ k σ) (c d a : ℝ) : ContDiff ℝ k (piece σ c d a) :=
  contDiff_const.add (contDiff_const.mul (hσ.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))))

theorem square_regular (hσ : ContDiff ℝ k σ) (c d : ℝ) : ContDiff ℝ k (square σ c d) :=
  (piece_regular hσ c d _).add (piece_regular hσ c (-d) _)

private lemma piece_deriv (hσ : ContDiff ℝ k σ) (hk : 0 < k) (c d a x : ℝ) :
    iteratedDeriv k (piece σ c d a) x =
      a * (d^k * iteratedDeriv k σ (c + d * x)) := by
  have he : ContDiff ℝ k (fun t => σ (c + t)) := hσ.comp (contDiff_const.add contDiff_id)
  have he' : ContDiff ℝ k (fun t => σ (c + d*t)) :=
    he.comp (contDiff_const.mul contDiff_id)
  unfold piece
  rw [iteratedDeriv_const_add hk, iteratedDeriv_const_mul he'.contDiffAt,
    iteratedDeriv_comp_const_mul he d, iteratedDeriv_comp_const_add]

private lemma d_id (n : ℕ) :
    iteratedDeriv (n+1) (fun x : ℝ => x) = fun _ => (0 : ℝ)^n := by
  induction n with
  | zero => funext x; simp
  | succ n ih => rw [iteratedDeriv_succ, ih]; funext x; simp

private lemma d_square (n : ℕ) :
    iteratedDeriv (n+2) (fun x : ℝ => x^2) = fun _ => (0 : ℝ)^n * 2 := by
  induction n with
  | zero =>
    have h : deriv (fun x : ℝ => x^2) = fun x => 2*x := by
      funext x
      rw [deriv_fun_pow differentiableAt_fun_id 2]
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, h]
    funext x
    rw [deriv_const_mul _ differentiableAt_fun_id]
    simp
  | succ n ih => rw [iteratedDeriv_succ, ih]; funext x; simp

variable {c : ℝ}

private lemma linear_high {n : ℕ} (hσ : ContDiff ℝ (↑(n+1 : ℕ)) σ)
    (hc : deriv σ c ≠ 0) : AtOrder (linear σ c) (fun x => x) (n+1) := by
  refine extend (fun z => z.1^n * iteratedDeriv (n+1) σ (c + z.1*z.2) / deriv σ c)
    ((continuous_fst.pow _).mul ((hσ.continuous_iteratedDeriv _ le_rfl).comp
      (continuous_const.add (continuous_fst.mul continuous_snd))) |>.div_const _) ?_ ?_
  · intro d hd x
    unfold linear
    rw [piece_deriv hσ (Nat.succ_pos n), pow_succ]
    field_simp
  · intro x
    simp only [d_id, zero_mul, add_zero]
    cases n with
    | zero => simp [div_self hc]
    | succ n => simp

theorem linear_converges (hσ : ContDiff ℝ k σ) (hk : 1 ≤ k) (hc : deriv σ c ≠ 0)
    (j : ℕ) (hj : j ≤ k) : AtOrder (linear σ c) (fun x => x) j := by
  have h₁ : ContDiff ℝ (↑(1 : ℕ)) σ := hσ.of_le (Nat.cast_le.mpr hk)
  cases j with
  | zero =>
    apply descend _ _ _ (linear_high (n := 0) h₁ hc)
    · intro d
      rw [iteratedDeriv_zero]
      exact (piece_regular h₁ c d _).differentiable (by simp)
    · simp
    · intro d
      simp [linear, piece]
  | succ n => exact linear_high (hσ.of_le (Nat.cast_le.mpr hj)) hc

private lemma square_high {n : ℕ} (hσ : ContDiff ℝ (↑(n+2 : ℕ)) σ)
    (hc : iteratedDeriv 2 σ c ≠ 0) : AtOrder (square σ c) (fun x => x^2) (n+2) := by
  let D := iteratedDeriv (n+2) σ
  have hD : Continuous D := hσ.continuous_iteratedDeriv _ le_rfl
  refine extend (fun z => (z.1^n * D (c + z.1*z.2) + (-z.1)^n * D (c + (-z.1)*z.2))
      / iteratedDeriv 2 σ c) ?_ ?_ ?_
  · exact (((continuous_fst.pow _).mul (hD.comp
      (continuous_const.add (continuous_fst.mul continuous_snd)))).add
      ((continuous_fst.neg.pow _).mul (hD.comp
      (continuous_const.add (continuous_fst.neg.mul continuous_snd))))).div_const _
  · intro d hd x
    unfold square
    dsimp only
    rw [iteratedDeriv_add (piece_regular hσ c d _).contDiffAt
      (piece_regular hσ c (-d) _).contDiffAt, piece_deriv hσ (by omega),
      piece_deriv hσ (by omega), pow_add, pow_add, neg_sq]
    unfold D
    field_simp
  · intro x
    simp only [d_square, neg_zero, zero_mul, add_zero]
    cases n with
    | zero =>
      simp only [D, zero_add, pow_zero, one_mul]
      field_simp
      ring
    | succ n => simp

private lemma square_origin (hσ : ContDiff ℝ (↑(1 : ℕ)) σ) (c d : ℝ) :
    iteratedDeriv 1 (square σ c d) 0 = iteratedDeriv 1 (fun x : ℝ => x^2) 0 := by
  unfold square
  dsimp only
  rw [iteratedDeriv_add (piece_regular hσ c d _).contDiffAt
    (piece_regular hσ c (-d) _).contDiffAt, piece_deriv hσ (by decide),
    piece_deriv hσ (by decide), iteratedDeriv_one, iteratedDeriv_one]
  rw [deriv_fun_pow (f := fun x : ℝ => x) differentiableAt_fun_id]
  simp

theorem square_converges (hσ : ContDiff ℝ k σ) (hk : 2 ≤ k)
    (hc : iteratedDeriv 2 σ c ≠ 0) (j : ℕ) (hj : j ≤ k) :
    AtOrder (square σ c) (fun x => x^2) j := by
  have h₂ : ContDiff ℝ (↑(2 : ℕ)) σ := hσ.of_le (Nat.cast_le.mpr hk)
  have hs : ContDiff ℝ (↑(2 : ℕ)) (fun x : ℝ => x^2) := contDiff_id.pow 2
  have h1 : AtOrder (square σ c) (fun x => x^2) 1 := by
    apply descend _ _ _ (square_high (n := 0) h₂ hc)
    · intro d
      exact (square_regular h₂ c d).differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (by decide))
    · exact hs.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (by decide))
    · exact square_origin (h₂.of_le (Nat.cast_le.mpr (by decide))) c
  match j with
  | 0 =>
    apply descend _ _ _ h1
    · intro d
      exact (square_regular h₂ c d).differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (by decide))
    · exact hs.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (by decide))
    · intro d
      simp [square, piece]
  | 1 => exact h1
  | n+2 => exact square_high (hσ.of_le (Nat.cast_le.mpr hj)) hc

open ContactNN

/-- Nonaffinity suffices to choose one center for both differences. -/
theorem exists_center (hσ : ContDiff ℝ k σ) (hk : 2 ≤ k) (hna : Nonaffine σ) :
    ∃ c, deriv σ c ≠ 0 ∧ iteratedDeriv 2 σ c ≠ 0 := by
  by_contra! hn
  have h₂ : ContDiff ℝ (↑(2 : ℕ)) σ := hσ.of_le (Nat.cast_le.mpr hk)
  have h' : Differentiable ℝ (deriv σ) := by
    rw [← iteratedDeriv_one]
    exact h₂.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (by decide))
  have hz (x : ℝ) : deriv (deriv σ) x = 0 := by
    by_contra hne
    have hne' : iteratedDeriv 2 σ x ≠ 0 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hne
    have ht := (h₂.continuous_iteratedDeriv 2 le_rfl).continuousAt.eventually_ne hne'
    have heq : deriv σ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [ht] with y hy
      exact by_contra fun h => hy (hn y h)
    exact hne (heq.deriv_eq.trans (deriv_const x 0))
  have hconst := is_const_of_deriv_eq_zero h' hz
  have hd := h₂.differentiable (by simp)
  let a := deriv σ 0
  have he (x : ℝ) : HasDerivAt (fun t => σ t - a*t) 0 x := by
    have hh := (hd x).hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul a)
    rwa [mul_one, hconst x 0, sub_self] at hh
  have hv := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt) (fun x => (he x).deriv)
  apply hna
  refine ⟨a, σ 0, ?_⟩
  intro x
  have hh := hv x 0
  linarith

private theorem follows_of_orders {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {d x : ℕ → ℝ} {p : ℝ}
    (hd : Tendsto d atTop (𝓝[≠] 0)) (hx : Tendsto x atTop (𝓝 p))
    (hF : ∀ t, ContDiff ℝ k (F t)) (hf : ContDiff ℝ k f)
    (h : ∀ j, j ≤ k → AtOrder F f j) :
    Follows7 k x p (fun n => F (d n)) f := by
  refine ⟨fun n => hF _, hf, ?_⟩
  intro j hj
  have ht : Tendsto (fun n => iteratedDeriv j (F (d n)) (x n)) atTop
      (𝓝 (iteratedDeriv j f p)) := by
    have hl := ((hf.continuous_iteratedDeriv j (Nat.cast_le.mpr hj)).tendsto p).comp hx
    have hb : ∀ᶠ n in atTop, x n ∈ Metric.closedBall (0 : ℝ) (‖p‖+1) :=
      hx.eventually (Metric.closedBall_mem_nhds_of_mem
        (by simp [Metric.mem_ball]))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb, hd.eventually (h j hj (‖p‖+1) (by positivity) _ (half_pos hε)),
      Metric.tendsto_nhds.mp hl _ (half_pos hε)] with n hn he hf'
    exact lt_of_le_of_lt (dist_triangle _ (iteratedDeriv j f (x n)) _)
      ((add_lt_add (show dist _ _ < ε/2 by rw [dist_eq_norm]; exact he _ hn) hf').trans_eq
        (add_halves ε))
  simp only [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).continuous.tendsto _).comp ht

variable {ι : Type} [Fintype ι]

lemma pairing_regular (w : Vec ι) : ContDiff ℝ k (pairing w) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_pi.mp contDiff_id i)

theorem linear_follows (hσ : ContDiff ℝ k σ) (hk : 1 ≤ k) (hc : deriv σ c ≠ 0)
    (w : Vec ι) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝[≠] 0))
    {x : ℕ → Vec ι} {p : Vec ι} (hx : Tendsto x atTop (𝓝 p)) :
    Follows7 k x p (fun n y => linear σ c (d n) (pairing w y)) (pairing w) := by
  have hw := Follows7.fixed hx (pairing_regular (k := k) w)
  exact hw.comp (follows_of_orders hd hw.val
    (fun t => piece_regular hσ c t _) contDiff_id (linear_converges hσ hk hc))

theorem square_follows (hσ : ContDiff ℝ k σ) (hk : 2 ≤ k) (hc : iteratedDeriv 2 σ c ≠ 0)
    (w : Vec ι) (a : ℝ) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝[≠] 0))
    {x : ℕ → Vec ι} {p : Vec ι} (hx : Tendsto x atTop (𝓝 p)) :
    Follows7 k x p (fun n y => a * square σ c (d n) (pairing w y))
      (fun y => a * (pairing w y)^2) := by
  have hw := Follows7.fixed hx (pairing_regular (k := k) w)
  have h := follows_of_orders hd hw.val (square_regular hσ c)
    (contDiff_id.pow 2) (square_converges hσ hk hc)
  exact (hw.comp h).post (contDiff_const.mul contDiff_id)

lemma piece_ridge (σ : ℝ → ℝ) (c d a b : ℝ) (w : Vec ι) :
    (fun x => b * piece σ c d a (pairing w x)) =
      ridge σ (-(b*a*σ c)) (b*a) (d • w) c := by
  funext x
  have hp : pairing (d • w) x = d * pairing w x := by
    simp [pairing, Finset.mul_sum, mul_assoc]
  simp only [ridge, piece, hp, add_comm (d * pairing w x) c]
  ring

variable [DecidableEq ι]

theorem linear_one (σ : ℝ → ℝ) (c d : ℝ) (w : Vec ι) :
    One σ (affine (fun x => linear σ c d (pairing w x)) 0) := by
  have e := piece_ridge σ c d (d * deriv σ c)⁻¹ 1 w
  simp only [one_mul] at e
  unfold linear
  rw [e]
  exact .A _ _ _ _

/-- Adding the potentials before taking limits is essential. -/
theorem compose_B {u v : Vec ι → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    unlegendre ∘ affine 0 (u + v) ∘ legendre =
      (unlegendre ∘ affine 0 u ∘ legendre) ∘ (unlegendre ∘ affine 0 v ∘ legendre) := by
  have hadd (x : Vec ι) : grad (u+v) x = grad u x + grad v x := by
    funext i
    simp [grad, fderiv_add (hu x) (hv x)]
  have hg (x : Vec ι) : grad 0 x = 0 := by funext i; simp [grad]
  funext y
  simp only [Function.comp_apply, legPairInverse.2 _]
  rcases h : legendre y with ⟨q,p,z⟩
  simp [affine, hg, hadd, add_comm, add_left_comm]

theorem square_one (hσ : ContDiff ℝ k σ) (hk : 1 ≤ k) (c d : ℝ) (w : Vec ι) (a : ℝ) :
    One σ (unlegendre ∘ affine 0 (fun x => a * square σ c d (pairing w x)) ∘ legendre) := by
  let b := (d^2 * iteratedDeriv 2 σ c)⁻¹
  let u (e : ℝ) : Vec ι → ℝ := fun x => a * piece σ c e b (pairing w x)
  have he : (fun x => a * square σ c d (pairing w x)) = u d + u (-d) := by
    funext x
    simp only [u, b, square, Pi.add_apply, mul_add]
  have hu (e : ℝ) : Differentiable ℝ (u e) := by
    have h : ContDiff ℝ k (u e) :=
      contDiff_const.mul ((piece_regular hσ c e b).comp (pairing_regular w))
    exact h.differentiable (by exact_mod_cast hk)
  have ho (e : ℝ) : One σ (unlegendre ∘ affine 0 (u e) ∘ legendre) := by
    unfold u
    rw [piece_ridge]
    exact .B _ _ _ _
  rw [he, compose_B (hu d) (hu (-d))]
  exact .comp (ho d) (ho (-d))

end ContNN.Neural
end
end

/-! # Formulas.lean -/
section

/-! # Coordinate formulas and inverse identities for the three generators -/
noncomputable section
namespace ContactNN
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma zero_grad (x : Vec ι) : grad 0 x = 0 := by
  funext i
  simp [grad]

theorem grad_pairing (w x : Vec ι) : grad (pairing w) x = w := by
  let L : Vec ι →L[ℝ] ℝ := ∑ i, w i • (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ)
  have he : pairing w = ⇑L := by
    funext u
    simp [L, pairing, ContinuousLinearMap.sum_apply]
  funext i
  unfold grad
  rw [he, L.hasFDerivAt.fderiv]
  simp [L, ContinuousLinearMap.sum_apply, Pi.single_apply]

theorem grad_quadratic (b : Vec ι) (a : ℝ) (x : Vec ι) :
    grad (fun y => (-a/2) * pairing b y ^ 2) x = -((a * pairing b x) • b) := by
  have hd : DifferentiableAt ℝ (pairing b) x :=
    (ContNN.Neural.pairing_regular (k := 1) b).differentiable (by simp) x
  funext i
  have he := congrFun (grad_pairing b x) i
  unfold grad at he ⊢
  rw [fderiv_const_mul (a := fun z => pairing b z ^ 2) (hd.pow 2), fderiv_fun_pow 2 hd]
  simp only [ContinuousLinearMap.smul_apply, he, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, two_smul, Nat.reduceSub, pow_one]
  ring

theorem D_apply (w : Vec ι) (p : Phase ι) :
    D w p = (p.1, Y w p, Real.exp (pairing w p.1) * p.2.2) := by
  rcases p with ⟨x,y,z⟩
  simp [D, affine, grad_pairing, zero_grad, Y]

theorem Q_apply (b : Vec ι) (a : ℝ) (p : Phase ι) :
    Q b a p = (p.1 + (a * pairing b p.2.1) • b, p.2.1, p.2.2 + (a/2) * pairing b p.2.1 ^ 2) := by
  rcases p with ⟨x,y,z⟩
  unfold Q
  rw [pLayerFormula]
  simp only [Pi.zero_apply, Real.exp_zero, one_smul, zero_grad, smul_zero,
    sub_zero, grad_quadratic, sub_neg_eq_add]
  rw [dot_flip y (x + _), dot_addL, dot_smulL, dot_flip x y]
  congr 2
  ring

theorem Q_fst (b : Vec ι) (a : ℝ) (p : Phase ι) :
    (Q b a p).1 = p.1 + (a * pairing b p.2.1) • b := by rw [Q_apply]

theorem R_apply (h : ℝ) (p : Phase ι) :
    R h p = (p.1,p.2.1,p.2.2+h) := by
  rcases p with ⟨x,y,z⟩
  have hc : grad (fun _ : Vec ι => h) y = 0 := by funext i; simp [grad]
  unfold R
  rw [pLayerFormula]
  simp [zero_grad, hc]
  ring

theorem D_inv (w : Vec ι) : Function.LeftInverse (D (-w)) (D w) := by
  rintro ⟨x,y,z⟩
  have he : pairing (-w) x = -pairing w x := by
    simp [pairing, Finset.sum_neg_distrib]
  rw [D_apply, D_apply]
  simp only [Y, he, smul_neg, mul_smul, ← sub_eq_add_neg, ← smul_sub, add_sub_cancel_right]
  simp [smul_smul, ← Real.exp_add, ← mul_assoc]

theorem Q_inv (b : Vec ι) (a : ℝ) : Function.LeftInverse (Q b (-a)) (Q b a) := by
  rintro ⟨x,y,z⟩
  rw [Q_apply, Q_apply]
  simp [neg_mul, neg_smul, neg_div]

theorem R_inv (h : ℝ) : Function.LeftInverse (R (ι := ι) (-h)) (R h) := by
  rintro ⟨x,y,z⟩
  rw [R_apply, R_apply]
  simp

end ContactNN
end
end

/-! # Factors.lean -/
section

/-! # Pullback factors of the elementary maps of Γ -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Scales (F : MapE ι) (m : Ham ι) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ x, 0 < m x) ∧ ∀ x v, pull F x v = m x * alpha x v

omit [DecidableEq ι] in
theorem Scales.contact {F : MapE ι} {m : Ham ι} (h : Scales F m) : Contact false F :=
  fun x => ⟨m x,h.2.1 x,by simp,h.2.2 x⟩

omit [DecidableEq ι] in
theorem Scales.comp {F G : MapE ι} {m n : Ham ι} (hg : Scales G n) (hf : Scales F m) :
    Scales (G ∘ F) (fun x => n (F x) * m x) := by
  refine ⟨hg.1.comp hf.1, fun x => mul_pos (hg.2.1 _) (hf.2.1 _),fun x v => ?_⟩
  unfold pull
  rw [fderiv_comp x (hg.1.differentiable (by simp) _) (hf.1.differentiable (by simp) _)]
  change pull G (F x) (fderiv ℝ F x v) = _
  rw [hg.2.2, mul_assoc,← hf.2.2]
  rfl

theorem D_scales (w : Vec ι) : Scales (D w) (fun x => Real.exp (pairing w x.1)) := by
  have l : Scalar id (pairing w) := by
    simpa [ridge] using (show Scalar id (fun x => (0:ℝ) + 1 * id (pairing w x + 0)) from
      ridge_scalar id 0 1 w 0)
  have hn : Net false id (D w) := .layer ⟨_,_,l,zero_scalar _,by simp,.inl rfl⟩
  obtain ⟨_,ha⟩ := affine_rule (σ := id) contDiff_id _ _ l (zero_scalar _)
  refine ⟨regular_net contDiff_id hn,fun _ => Real.exp_pos _,fun x v => ?_⟩
  unfold D pull alpha
  rw [(ha x v).1, (ha x v).2, ← grad_pair, ← grad_pair]
  simp only [affine, pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem strict_B {g : Vec ι → ℝ} (hg : Scalar (fun x : ℝ => x^2) g) :
    Scales (liftMap true 0 g) (fun _ => 1) := by
  have h : Layer true (fun x : ℝ => x^2) (liftMap true 0 g) :=
    ⟨_,_,zero_scalar _,hg,fun _ => rfl,.inr rfl⟩
  refine ⟨regular_net (contDiff_id.pow 2) (.layer h),fun _ => one_pos,fun x v => ?_⟩
  obtain ⟨a,_,ha,he⟩ := (contact_layer (contDiff_id.pow 2) _ h).2 x
  exact (ha rfl) ▸ he v

theorem Q_scales (b : Vec ι) (a : ℝ) : Scales (Q b a) (fun _ => 1) := by
  apply strict_B
  exact ⟨1,0,fun _ => -a/2,fun _ => 0,fun _ => b, fun x => by simp⟩

theorem R_scales (h : ℝ) : Scales (R (ι := ι) h) (fun _ => 1) := by
  apply strict_B
  exact ⟨0,h,0,0,0, fun x => by simp⟩

def frameMap (w v b : Vec ι) (a : ℝ) := D (-v) ∘ Q b a ∘ D w
def frameInv (w v b : Vec ι) (a : ℝ) := D (-w) ∘ Q b (-a) ∘ D v

theorem frame_scales (w v b : Vec ι) (a : ℝ) :
    Scales (frameMap w v b a) (fun x =>
    Real.exp (pairing (-v) (Q b a (D w x)).1) * (1 * Real.exp (pairing w x.1))) :=
  (D_scales (-v)).comp ((Q_scales b a).comp (D_scales w))

theorem inv_scales (w v b : Vec ι) (a : ℝ) :
    Scales (frameInv w v b a) (fun x =>
    Real.exp (pairing (-w) (Q b (-a) (D v x)).1) * (1 * Real.exp (pairing v x.1))) :=
  (D_scales (-w)).comp ((Q_scales b (-a)).comp (D_scales v))

end ContactNN
end
end

/-! # Group.lean -/
section

/-! # Γ is a group of smooth coorientation-preserving contactomorphisms. -/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : MapE ι}

theorem Gamma.inverse (hf : Gamma F) :
    ∃ G, Gamma G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F := by
  induction hf with
  | D w =>
    refine ⟨_, .D (-w), D_inv w, ?_⟩
    simpa only [neg_neg] using (D_inv (-w)).rightInverse
  | Q b a =>
    refine ⟨_, .Q b (-a), Q_inv b a, ?_⟩
    simpa only [neg_neg] using (Q_inv b (-a)).rightInverse
  | R h =>
    refine ⟨_, .R (-h), R_inv h, ?_⟩
    simpa only [neg_neg] using (R_inv (ι := ι) (-h)).rightInverse
  | id => exact ⟨_, .id, fun _ => rfl, fun _ => rfl⟩
  | comp _ _ hG hF =>
    obtain ⟨A,hA,lA,rA⟩ := hG
    obtain ⟨B,hB,lB,rB⟩ := hF
    exact ⟨B ∘ A, .comp hB hA, lA.comp lB, (rB.leftInverse.comp rA.leftInverse).rightInverse⟩

theorem Gamma.scales (hf : Gamma F) : ∃ m, Scales F m := by
  induction hf with
  | D w => exact ⟨_,D_scales w⟩
  | Q b a => exact ⟨_,Q_scales b a⟩
  | R h => exact ⟨_,R_scales h⟩
  | id =>
    refine ⟨fun _ => 1, contDiff_id, fun _ => one_pos, ?_⟩
    intro x v
    simp [pull]
  | comp _ _ hG hF =>
    obtain ⟨_,hg⟩ := hG
    obtain ⟨_,hf⟩ := hF
    exact ⟨_,hg.comp hf⟩

theorem Gamma.smooth (hf : Gamma F) : ContDiff ℝ ∞ F := hf.scales.choose_spec.1

theorem Gamma.contact (hf : Gamma F) : Contact false F := hf.scales.choose_spec.contact

theorem Gamma.diffeo (hf : Gamma F) : Diffeo F := by
  obtain ⟨G,hG,hl,hr⟩ := hf.inverse
  exact ⟨hf.smooth,G,hG.smooth,hl,hr⟩

end ContactNN
end
end

/-! # Conjugates.lean -/
section

/-! # Conjugating the Reeb flow

F ∘ Tₕ = Rₕ ∘ F. Differentiating at zero and applying the contact form
gives exactly the reciprocal of the pullback factor of F. Uniqueness of
the contact generator then identifies the entire vector field.
-/
noncomputable section
namespace ContactNN
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inverse_frames (w v b : Vec ι) (a : ℝ) :
    Function.LeftInverse (frameInv w v b a) (frameMap w v b a) ∧
    Function.RightInverse (frameInv w v b a) (frameMap w v b a) := by
  have dr (u : Vec ι) : Function.LeftInverse (D u) (D (-u)) := by
    simpa using D_inv (-u)
  have qr : Function.LeftInverse (Q b a) (Q b (-a)) := by
    simpa using Q_inv b (-a)
  constructor
  · intro x
    simp only [frameInv,frameMap,Function.comp_apply,dr v _,Q_inv b a _,D_inv w _]
  · intro x
    simp only [frameInv,frameMap,Function.comp_apply,dr w _,qr _,D_inv v _]

theorem frame_factor (w v b : Vec ι) (a : ℝ) (x y : Phase ι) :
    pull (frameMap w v b a) x y = (model w v b a x)⁻¹ * alpha x y := by
  rw [(frame_scales w v b a).2.2]
  dsimp only [model]
  rw [one_mul,← Real.exp_add,← Real.exp_neg]
  have neg_dot (z : Vec ι) : pairing (-v) z = -pairing v z := by
    simp [pairing,Finset.sum_neg_distrib]
  have sub_dot : pairing (v-w) x.1 = pairing v x.1 - pairing w x.1 := by
    simp [pairing,sub_mul,Finset.sum_sub_distrib]
  rw [Q_fst,D_apply,neg_dot,sub_dot,dot_flip v (_ + _),dot_addL,dot_smulL,dot_flip b v,
    dot_flip x.1 v]
  congr 2
  ring

theorem R_joint : ContDiff ℝ ∞ (Function.uncurry (R (ι := ι))) := by
  have e : Function.uncurry (R (ι := ι)) =
      fun z : ℝ × Phase ι => (z.2.1,z.2.2.1,z.2.2.2+z.1) :=
    funext fun z => R_apply z.1 z.2
  rw [e]
  exact contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.add contDiff_fst))

theorem reeb_curve (x : Phase ι) : HasDerivAt (fun h => R h x) reeb 0 := by
  simp_rw [R_apply]
  exact (hasDerivAt_const (0:ℝ) x.1).prodMk ((hasDerivAt_const (0:ℝ) x.2.1).prodMk
    ((hasDerivAt_id' (0:ℝ)).const_add x.2.2))

theorem shifts_good (t : ℝ) : Diffeo (R (ι := ι) t) ∧ Contact false (R (ι := ι) t) := by
  have l : Function.LeftInverse (R (ι := ι) (-t)) (R t) := by
    intro x
    rw [R_apply,R_apply]
    simp
  have r : Function.RightInverse (R (ι := ι) (-t)) (R t) := by
    intro x
    rw [R_apply,R_apply]
    simp
  exact ⟨⟨(R_scales t).1,_,(R_scales (-t)).1,l,r⟩,(R_scales t).contact⟩

set_option maxHeartbeats 800000 in
theorem conjugate_realizes {F I : MapE ι} {g : Ham ι}
    (hf : Diffeo F ∧ Contact false F) (hi : Diffeo I ∧ Contact false I)
    (l : Function.LeftInverse I F) (r : Function.RightInverse I F)
    (fG : Gamma F) (iG : Gamma I)
    (pos : ∀ x, 0 < g x)
    (sc : ∀ x y, pull F x y = (g x)⁻¹ * alpha x y) :
    ∃ P : ℝ → MapE ι, (∀ h, Gamma (P h)) ∧ P 0 = id ∧
      ContDiff ℝ ∞ (Function.uncurry P) ∧
      ∀ y, HasDerivAt (fun h => P h y) (field g y) 0 := by
  let P : ℝ → MapE ι := fun t => I ∘ R t ∘ F
  have gp : ∀ t, Diffeo (P t) ∧ Contact false (P t) :=
    fun t => good_comp7 hi (good_comp7 (shifts_good t) hf)
  have e0 : P 0 = id := by
    funext x
    change I (R 0 (F x)) = x
    rw [R_apply,add_zero]
    exact l x
  have sm : ContDiff ℝ ∞ (Function.uncurry P) :=
    hi.1.1.comp (R_joint.comp (contDiff_fst.prodMk (hf.1.1.comp contDiff_snd)))
  have p : PathTo false (P 1) P := ⟨sm,e0,rfl,gp⟩
  obtain ⟨H,_,_,flow⟩ := smooth_generator7 p
  have at0 (x : Phase ι) : HasDerivAt (fun h => P h x) (field (H 0) x) 0 := by
    simpa only [e0,id_eq] using flow 0 x
  have hH : H 0 = g := by
    funext x
    have d := ((hf.1.1.differentiable (by simp)) (P 0 x)).hasFDerivAt.comp_hasDerivAt 0 (at0 x)
    have eq : F ∘ (fun h => P h x) = fun h => R h (F x) := funext fun h => r _
    change HasDerivAt (F ∘ (fun h => P h x)) (fderiv ℝ F (P 0 x) (field (H 0) x)) 0 at d
    rw [eq,e0,id_eq] at d
    have val : pull F x (field (H 0) x) = 1 := by
      unfold pull
      rw [d.unique (reeb_curve (F x)),alpha_reeb]
    rw [sc,alpha_field] at val
    simpa only [← mul_assoc,mul_inv_cancel₀ (pos x).ne',one_mul,mul_one] using
      congrArg (fun u => g x * u) val
  refine ⟨P,fun t => .comp iG (.comp (.R t) fG),e0,sm,?_⟩
  rw [← hH]
  exact at0

theorem model_realizes (w v b : Vec ι) (a : ℝ) :
    ∃ P : ℝ → MapE ι, (∀ h, Gamma (P h)) ∧ P 0 = id ∧
      ContDiff ℝ ∞ (Function.uncurry P) ∧
      ∀ y, HasDerivAt (fun h => P h y) (field (model w v b a) y) 0 := by
  obtain ⟨l,r⟩ := inverse_frames w v b a
  have f := frame_scales w v b a
  have i := inv_scales w v b a
  have gf : Diffeo (frameMap w v b a) ∧ Contact false (frameMap w v b a) :=
    ⟨⟨f.1,_,i.1,l,r⟩,f.contact⟩
  have gi : Diffeo (frameInv w v b a) ∧ Contact false (frameInv w v b a) :=
    ⟨⟨i.1,_,f.1,r,l⟩,i.contact⟩
  exact conjugate_realizes gf gi l r
    (.comp (.D (-v)) (.comp (.Q b a) (.D w)))
    (.comp (.D (-w)) (.comp (.Q b (-a)) (.D v)))
    (fun _ => Real.exp_pos _) (frame_factor w v b a)
end ContactNN
end
end

/-! # Sums.lean -/
section

/-!
# Finite products for linear combinations of Hamiltonians

If two smooth paths start at the identity, the derivative of their
pointwise composition is the sum of their derivatives at zero.
This argument only needs a derivative at zero for each model path.
The field identities use the coordinate calculations from ContactCore.
-/

noncomputable section
namespace ContactNN
open scoped ContDiff

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Realizes (g : Ham ι) : Prop :=
  ∃ P : ℝ → MapE ι, (∀ h, Gamma (P h)) ∧ P 0 = id ∧
  ContDiff ℝ ∞ (Function.uncurry P) ∧ ∀ y, HasDerivAt (fun h => P h y) (field g y) 0

private theorem fields_smul (a : ℝ) (f : Ham ι) : field (a • f) = a • field f := by
  funext x
  apply Prod.ext
  · funext i
    simp [field, dp, deriv_const_mul_field]
  apply Prod.ext
  · funext i
    simp [field, dq, dz, deriv_const_mul_field,mul_assoc]
  · simp [field,eulerP,dp,deriv_const_mul_field,mul_sub,Finset.mul_sum,mul_left_comm]

private theorem fields_add {f g : Ham ι} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    field (f + g) = field f + field g := by
  have F := hf.differentiable (by simp)
  have G := hg.differentiable (by simp)
  have D : Differentiable ℝ (f + g) := (hf.add hg).differentiable (by simp)
  funext x
  have eq := ((F x).hasFDerivAt.add (G x).hasFDerivAt).fderiv
  ext i <;> simp [field,eulerP,h7_dq (f+g) D,h7_dp (f+g) D,h7_dz (f+g) D,h7_dq f F,h7_dq g G,
    h7_dp f F,h7_dp g G,h7_dz f F,h7_dz g G,eq,mul_add,Finset.sum_add_distrib] <;> ring

/-- Chain rule at the identity for a product with two varying factors. -/
theorem product_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : ℝ → E → E} (hP : ContDiff ℝ ∞ (Function.uncurry P))
    (p : P 0 = id) (q : Q 0 = id) {x u v : E}
    (h₁ : HasDerivAt (fun t => P t x) u 0) (h₂ : HasDerivAt (fun t => Q t x) v 0) :
    HasDerivAt (fun t => P t (Q t x)) (u+v) 0 := by
  let F := Function.uncurry P
  let A := fderiv ℝ F (0,x)
  have d : HasFDerivAt F A (0,x) := ((hP.differentiable (by simp)) _).hasFDerivAt
  have htime : A (1,0) = u := by
    have d₁ : HasFDerivAt F A ((fun t : ℝ => (t,x)) 0) := d
    have e := d₁.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
    exact e.unique h₁
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hspace : A (0,v) = v := by
    have d' : HasFDerivAt F A ((fun t : ℝ => (0, x + t • v)) 0) := by simpa
    have h := d'.comp_hasDerivAt 0 ((hasDerivAt_const _ (0:ℝ)).prodMk hpath)
    exact h.unique (by simpa [Function.comp_def,F,p] using hpath)
  have d' : HasFDerivAt F A ((fun t : ℝ => (t,Q t x)) 0) := by simpa [q]
  have ha : A (1,v) = u+v := by
    rw [show ((1:ℝ),v) = ((1:ℝ),(0:E)) + (0,v) by simp, map_add, htime, hspace]
  rw [← ha]
  exact d'.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk h₂)

theorem Realizes.add {f g : Ham ι} (a : Realizes f) (b : Realizes g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Realizes (f+g) := by
  obtain ⟨P,hP,p,sp,dp⟩ := a
  obtain ⟨Q,hQ,q,sq,dq⟩ := b
  refine ⟨fun t => P t ∘ Q t, fun t => .comp (hP t) (hQ t), by simp [p,q],
    sp.comp (contDiff_fst.prodMk sq), fun x => ?_⟩
  rw [fields_add hf hg]
  exact product_deriv sp p q (dp x) (dq x)

theorem Realizes.smul (a : ℝ) {f : Ham ι} (h : Realizes f) : Realizes (a • f) := by
  obtain ⟨P,hP,p,sp,dp⟩ := h
  refine ⟨fun t => P (a*t), fun t => hP _, by simpa,
    sp.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun x => ?_⟩
  rw [fields_smul]
  have d : HasDerivAt (fun t : ℝ => a*t) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
  have e : HasDerivAt (fun t => P t x) (field f x) (a * 0) := by simpa using dp x
  exact e.scomp 0 d

theorem realizes_span (models : ∀ w v b : Vec ι, ∀ a : ℝ, Realizes (model w v b a))
    {g : Ham ι} (hg : g ∈ Hspan ι) : Realizes g := by
  unfold Hspan at hg
  induction hg using Submodule.span_induction with
  | mem f h => obtain ⟨w,v,b,a,rfl⟩ := h; exact models w v b a
  | zero => simpa using (models 0 0 0 0).smul 0
  | add _ _ ha hb a b => exact a.add b (span_sm ha) (span_sm hb)
  | smul c _ _ h => exact h.smul c

end ContactNN
end
end

/-! # Moving.lean -/
section

/-!
# Finite products in moving coordinates

This file proves the finite iteration for the moving-frame estimate.
The analytic data are explicit hypotheses. For the paper, `D f g` is the
C^r error on K, `B f g` is the error on the larger ball, and `R` means
C^r regularity. The step estimate comes from the common-step lemma. The proofs work for
any choices of these data satisfying the indicated estimates.
-/

namespace ContNN.Moving

variable {X : Type*}

/-- Ordered product of the first k maps, starting at the identity. -/
def prefixMap (P : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k + 1 => P k ∘ prefixMap P k

/-- Change coordinates from the frame a at the start to b at the end. -/
def step (a b : X ≃ X) (P : X → X) : X → X := b.symm ∘ P ∘ a

/-- Intermediate frames cancel. This holds without regularity assumptions. -/
theorem cancel_frames (ψ : ℕ → X ≃ X) (P : ℕ → X → X)
    (h0 : ψ 0 = Equiv.refl X) (k : ℕ) :
    (ψ k) ∘ prefixMap (fun i => step (ψ i) (ψ (i + 1)) (P i)) k = prefixMap P k := by
  induction k with
  | zero => rw [h0]; rfl
  | succ k ih =>
    funext x
    simp only [prefixMap, Function.comp_apply, step, Equiv.apply_symm_apply]
    exact congrArg (P k) (congrFun ih x)

/-- Closure under composition suffices for membership of any prefix. -/
theorem prefix_mem (Γ : (X → X) → Prop) (hi : Γ id)
    (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g)) (P : ℕ → X → X)
    {m : ℕ} (hp : ∀ i < m, Γ (P i)) : Γ (prefixMap P m) := by
  induction m with
  | zero => exact hi
  | succ k ih =>
    exact hc _ _ (hp k (Nat.lt_succ_self k))
      (ih (fun i hi' => hp i (Nat.lt_succ_of_lt hi')))

/-- Explicit assumptions on a class of regular maps and its two error functions.
The estimate `compose` is the composition estimate applied to the difference E − id. -/
structure ErrorData (R : (X → X) → Prop)
    (D B : (X → X) → (X → X) → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  start : R id
  zero : D id id = 0
  closed : ∀ E u, R E → R u → R (E ∘ u)
  triangle : ∀ E u, R E → R u → D (E ∘ u) id ≤ D (E ∘ u) u + D u id
  compose : ∀ E u, R E → R u → D u id ≤ 1 → D (E ∘ u) u ≤ C * B E id

variable {R Γ : (X → X) → Prop} {D B : (X → X) → (X → X) → ℝ} {C : ℝ}

/-- All intermediate maps stay in the unit neighborhood where the
composition bound applies. The conclusion at k=m is the total error bound. -/
theorem prefix_bound (data : ErrorData R D B C) (E : ℕ → X → X)
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (hbudget : (m : ℝ) * a ≤ 1)
    (hstep : ∀ i < m, R (E i) ∧ C * B (E i) id ≤ a)
    (k : ℕ) (hk : k ≤ m) :
    R (prefixMap E k) ∧ D (prefixMap E k) id ≤ (k : ℝ) * a := by
  induction k with
  | zero =>
    exact ⟨data.start, by simp only [prefixMap, data.zero, Nat.cast_zero, zero_mul, le_refl]⟩
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨hu, he⟩ := ih hkm.le
    obtain ⟨hr, hsmall⟩ := hstep k hkm
    have hstay : D (prefixMap E k) id ≤ 1 :=
      he.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm.le) ha).trans hbudget)
    refine ⟨data.closed _ _ hr hu, ?_⟩
    rw [prefixMap]
    calc
      _ ≤ D (E k ∘ prefixMap E k) (prefixMap E k) + D (prefixMap E k) id :=
        data.triangle _ _ hr hu
      _ ≤ a + (k : ℝ) * a := add_le_add
        ((data.compose _ _ hr hu hstay).trans hsmall) he
      _ = (↑(k + 1) : ℝ) * a := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- The small-step property needed from the common-step lemma. Only the individual
product at a specified (s,h) is required, so the chosen family may vary. -/
def SmallSteps (ψ : ℝ → X ≃ X) (Γ R : (X → X) → Prop)
    (B : (X → X) → (X → X) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ s h : ℝ, 0 ≤ s → 0 < h → h < h₀ → s + h ≤ 1 →
    ∃ P : X → X, Γ P ∧ R (step (ψ s) (ψ (s+h)) P) ∧
      B (step (ψ s) (ψ (s+h)) P) id ≤ η * h

/-- Given the two analytic estimates, find an actual word in Γ and
a map close to the identity whose pushforward by ψ₁ is that word. -/
theorem word_in_moving_frame (ψ : ℝ → X ≃ X) (h0 : ψ 0 = Equiv.refl X)
    (hi : Γ id) (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g))
    (data : ErrorData R D B C) (hs : SmallSteps ψ Γ R B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ u : X → X, R u ∧ D u id ≤ δ ∧ Γ ((ψ 1) ∘ u) := by
  obtain ⟨h₀, hpos, hchoice⟩ := hs (δ / C) (div_pos hδ data.pos)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  let m := n + 1
  let h : ℝ := 1 / (n + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hm : (m : ℝ) * h = 1 := by
    change (↑(n + 1) : ℝ) * (1 / ((n : ℝ) + 1)) = 1
    rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  let frame : ℕ → X ≃ X := fun k => ψ ((k : ℝ) * h)
  have start : frame 0 = Equiv.refl X := by simpa [frame] using h0
  have finish : frame m = ψ 1 := by unfold frame; rw [hm]
  have hget : ∀ k : ℕ, ∃ P : X → X, k < m →
      Γ P ∧ R (step (frame k) (frame (k+1)) P) ∧
      C * B (step (frame k) (frame (k+1)) P) id ≤ δ * h := by
    intro k
    by_cases hk : k < m
    · have next : (↑(k + 1) : ℝ) * h = (k : ℝ) * h + h := by
        rw [Nat.cast_succ, add_mul, one_mul]
      have hk' : (↑(k + 1) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
      have htime : (k : ℝ) * h + h ≤ 1 :=
        next.symm.le.trans ((mul_le_mul_of_nonneg_right hk' hh.le).trans hm.le)
      obtain ⟨P, hP, hregular, he⟩ :=
        hchoice ((k : ℝ) * h) h (by positivity) hh hn htime
      refine ⟨P, fun _ => ?_⟩
      unfold frame
      rw [next]
      refine ⟨hP, hregular, (mul_le_mul_of_nonneg_left he data.pos.le).trans ?_⟩
      rw [← mul_assoc, mul_div_cancel₀ _ data.pos.ne']
    · exact ⟨id, fun bad => (hk bad).elim⟩
  choose P hp using hget
  let E := fun k => step (frame k) (frame (k+1)) (P k)
  have total : (m : ℝ) * (δ * h) = δ := by
    rw [mul_left_comm, hm, mul_one]
  obtain ⟨hu, he⟩ := prefix_bound data E m (mul_pos hδ hh).le
    (total.le.trans hδ1) (fun i hi' => (hp i hi').2) m le_rfl
  refine ⟨prefixMap E m, hu, he.trans total.le, ?_⟩
  rw [← finish, show (frame m) ∘ prefixMap E m = prefixMap P m from
    cancel_frames frame P start m]
  exact prefix_mem Γ hi hc P (fun i hi' => (hp i hi').1)

/-- The same product approximates the endpoint and has small normalized
error. The continuity hypothesis is the fixed-outer-map case of the composition lemma. -/
theorem endpoint (ψ : ℝ → X ≃ X) (h0 : ψ 0 = Equiv.refl X)
    (hi : Γ id) (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g))
    (data : ErrorData R D B C) (hs : SmallSteps ψ Γ R B)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ u : X → X, R u → D u id < ρ → D ((ψ 1) ∘ u) (ψ 1) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : X → X, Γ W ∧ D W (ψ 1) < ε ∧ D ((ψ 1).symm ∘ W) id < ε := by
  obtain ⟨ρ, hρ, hsmall⟩ := hcont ε hε
  let δ := min 1 (min (ρ/2) (ε/2))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hρ) (half_pos hε))
  have hδρ : δ < ρ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hδε : δ < ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  obtain ⟨u, hu, he, hword⟩ := word_in_moving_frame ψ h0 hi hc data hs hδ (min_le_left _ _)
  refine ⟨(ψ 1) ∘ u, hword, hsmall u hu (he.trans_lt hδρ), ?_⟩
  have cancel : (ψ 1).symm ∘ ((ψ 1) ∘ u) = u := by
    funext x
    exact (ψ 1).symm_apply_apply (u x)
  rw [cancel]
  exact he.trans_lt hδε

/-- Restricting the path to a shorter positive time interval preserves the
one-step estimate, with the same step-size threshold. -/
theorem smallSteps_rescale {ψ : ℝ → X ≃ X} (hs : SmallSteps ψ Γ R B)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    SmallSteps (fun t => ψ (τ * t)) Γ R B := by
  intro η hη
  obtain ⟨h₀, hpos, hchoice⟩ := hs η hη
  refine ⟨h₀, hpos, ?_⟩
  intro s h hstart hh hh₀ hend
  have hshort : τ * h ≤ h := mul_le_of_le_one_left hh.le hτ1
  have htime : τ * s + τ * h ≤ 1 := by
    rw [← mul_add]
    exact (mul_le_of_le_one_right hτ.le hend).trans hτ1
  obtain ⟨P, hP, hr, he⟩ :=
    hchoice _ _ (mul_nonneg hτ.le hstart) (mul_pos hτ hh) (hshort.trans_lt hh₀) htime
  simp only [mul_add]
  exact ⟨P, hP, hr, he.trans (mul_le_mul_of_nonneg_left hshort hη.le)⟩

/-- Approximation at every time in the closed interval, including time zero. -/
theorem endpoint_at (ψ : ℝ → X ≃ X) (h0 : ψ 0 = Equiv.refl X)
    (hi : Γ id) (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g))
    (data : ErrorData R D B C) (hs : SmallSteps ψ Γ R B)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ u : X → X, R u → D u id < ρ → D ((ψ τ) ∘ u) (ψ τ) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : X → X, Γ W ∧ D W (ψ τ) < ε ∧ D ((ψ τ).symm ∘ W) id < ε := by
  rcases hτ.eq_or_lt with heq | hpos
  · subst τ
    rw [h0]
    exact ⟨id, hi, data.zero.trans_lt hε, data.zero.trans_lt hε⟩
  · have result := endpoint (fun t => ψ (τ * t)) (by simpa only [mul_zero] using h0) hi hc
      data (smallSteps_rescale hs hpos hτ1) (by simpa only [mul_one] using hcont) hε
    simpa only [mul_one] using result

end ContNN.Moving
end

/-! # Estimates.lean -/
section

/-!
# The composition estimate in moving coordinates

We use the operator norms of the iterated Fréchet derivatives. In finite
dimensions these give the usual C^r topology. The comparison with coordinate
partial derivatives is not needed by the estimates in this file.
-/

noncomputable section
namespace ContNN.Moving

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Orders zero through r on K. Including zero in the set makes the
seminorm of every map on the empty compact set zero. -/
def jetValues (r : ℕ) (K : Set E) (f : E → F) : Set ℝ :=
  insert 0 {t | ∃ i ≤ r, ∃ x ∈ K, t = ‖iteratedFDeriv ℝ i f x‖}

/-- The compact C^r seminorm, used for C^r maps on compact sets. -/
def cNorm (r : ℕ) (K : Set E) (f : E → F) : ℝ := sSup (jetValues r K f)

/-- The local C^r error between two maps. -/
def cError (r : ℕ) (K : Set E) (f g : E → F) : ℝ := cNorm r K (f - g)

variable {r i : ℕ} {K : Set E} {f g : E → F}

theorem jetValues_bdd (hK : IsCompact K) (hf : ContDiff ℝ r f) :
    BddAbove (jetValues r K f) := by
  have bounds : ∀ n ≤ r, ∃ C : ℝ, ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine ⟨C, ?_⟩
      intro j hj x hx
      rw [Nat.eq_zero_of_le_zero hj, norm_iteratedFDeriv_zero]
      exact hC x hx
    | succ n ih =>
      intro hn
      obtain ⟨A, hA⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (Nat.cast_le.mpr hn)).continuousOn
      refine ⟨max A B, ?_⟩
      intro j hj x hx
      rcases hj.eq_or_lt with rfl | hj'
      · exact (hB x hx).trans (le_max_right _ _)
      · exact (hA j (Nat.le_of_lt_succ hj') x hx).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := bounds r le_rfl
  refine bddAbove_insert.mpr ⟨C, ?_⟩
  rintro t ⟨j, hj, x, hx, rfl⟩
  exact hC j hj x hx

theorem cNorm_nonneg (hK : IsCompact K) (hf : ContDiff ℝ r f) : 0 ≤ cNorm r K f :=
  le_csSup (jetValues_bdd hK hf) (Set.mem_insert _ _)

theorem norm_jet_le (hK : IsCompact K) (hf : ContDiff ℝ r f) (hi : i ≤ r)
    {x : E} (hx : x ∈ K) : ‖iteratedFDeriv ℝ i f x‖ ≤ cNorm r K f :=
  le_csSup (jetValues_bdd hK hf) (Set.mem_insert_of_mem _ ⟨i, hi, x, hx, rfl⟩)

theorem cNorm_le {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ i ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ a) : cNorm r K f ≤ a := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro t (rfl | ⟨j, hj, x, hx, rfl⟩)
  · exact ha
  · exact hb j hj x hx

theorem cNorm_zero (hK : IsCompact K) (r : ℕ) : cNorm r K (0 : E → F) = 0 := by
  refine le_antisymm (cNorm_le le_rfl ?_) (cNorm_nonneg hK contDiff_const)
  intro i hi x hx
  change ‖iteratedFDeriv ℝ i (fun _ : E => (0 : F)) x‖ ≤ 0
  rw [iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]

theorem cNorm_add_le (hK : IsCompact K) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    cNorm r K (f + g) ≤ cNorm r K f + cNorm r K g := by
  apply cNorm_le (add_nonneg (cNorm_nonneg hK hf) (cNorm_nonneg hK hg))
  intro i hi x hx
  rw [iteratedFDeriv_add_apply (hf.of_le (Nat.cast_le.mpr hi)).contDiffAt
    (hg.of_le (Nat.cast_le.mpr hi)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (norm_jet_le hK hf hi hx)
    (norm_jet_le hK hg hi hx))

theorem cError_triangle {p : E → F} (hK : IsCompact K) (hf : ContDiff ℝ r f)
    (hg : ContDiff ℝ r g) (hp : ContDiff ℝ r p) :
    cError r K f p ≤ cError r K f g + cError r K g p := by
  unfold cError
  rw [← sub_add_sub_cancel f g p]
  exact cNorm_add_le hK (hf.sub hg) (hg.sub hp)

/-- Compact-set composition estimate for a uniform bound M ≥ 1 on the
positive-order derivatives of the inner map. -/
theorem cNorm_comp_le {B : Set F} {p : F → G} {M : ℝ} (hB : IsCompact B)
    (hp : ContDiff ℝ r p) (hf : ContDiff ℝ r f) (hmap : Set.MapsTo f K B)
    (hM : 1 ≤ M) (hb : ∀ i, 1 ≤ i → i ≤ r → ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M) :
    cNorm r K (p ∘ f) ≤ (r.factorial * M ^ r) * cNorm r B p := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hC := cNorm_nonneg hB hp
  apply cNorm_le (by positivity)
  intro i hi x hx
  have hC' : ∀ j ≤ i, ‖iteratedFDeriv ℝ j p (f x)‖ ≤ cNorm r B p :=
    fun j hj => norm_jet_le hB hp (hj.trans hi) (hmap hx)
  have hM' : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f x‖ ≤ M ^ j := by
    intro j h1 hj
    apply (hb j h1 (hj.trans hi) x hx).trans
    simpa only [pow_one] using pow_le_pow_right₀ hM h1
  apply (norm_iteratedFDeriv_comp_le hp hf (Nat.cast_le.mpr hi) x hC' hM').trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hi)) (pow_le_pow_right₀ hM hi)
      (pow_nonneg hm i) (Nat.cast_nonneg _)) hC

theorem norm_id_jet_le (hi : 1 ≤ i) (x : E) : ‖iteratedFDeriv ℝ i id x‖ ≤ 1 := by
  cases i with
  | zero => exact (Nat.not_succ_le_zero _ hi).elim
  | succ j =>
    have hid : fderiv ℝ (id : E → E) = (fun _ => ContinuousLinearMap.id ℝ E) :=
      funext fun _ => fderiv_id
    rw [← norm_iteratedFDeriv_fderiv, hid]
    by_cases hj : j = 0
    · rw [hj, norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
      exact zero_le_one

variable {u : E → E} {B : Set E}

/-- The zeroth-order part of the seminorm controls the image of K. -/
theorem mapsTo_of_cError_le (hK : IsCompact K) (hKB : ∀ x ∈ K, Metric.closedBall x 1 ⊆ B)
    (hu : ContDiff ℝ r u) (he : cError r K u id ≤ 1) : Set.MapsTo u K B := by
  intro x hx
  apply hKB x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h := norm_jet_le hK (hu.sub contDiff_id) (Nat.zero_le r) hx
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans he

theorem norm_jet_le_two (hK : IsCompact K) (hu : ContDiff ℝ r u)
    (he : cError r K u id ≤ 1) (h1 : 1 ≤ i) (hi : i ≤ r) {x : E} (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ i u x‖ ≤ 2 := by
  have hv : ContDiff ℝ r (u - id) := hu.sub contDiff_id
  have hsum : u = (u - id) + id := (sub_add_cancel u id).symm
  rw [hsum, iteratedFDeriv_add_apply (hv.of_le (Nat.cast_le.mpr hi)).contDiffAt
    contDiff_id.contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_jet_le hK hv hi hx).trans he) (norm_id_jet_le h1 x)).trans (by norm_num))

/-- The analytic assumptions of the finite iteration hold for the compact
C^r error with the explicit constant r! · 2^r. -/
theorem cErrorData (r : ℕ) (hK : IsCompact K) (hB : IsCompact B)
    (hKB : ∀ x ∈ K, Metric.closedBall x 1 ⊆ B) :
    ErrorData (ContDiff ℝ r) (cError r K) (cError r B) (r.factorial * 2 ^ r) where
  pos := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (by positivity)
  start := contDiff_id
  zero := by rw [cError, sub_self, cNorm_zero hK]
  closed := fun _ _ hf hu => hf.comp hu
  triangle := fun _ _ hf hu => cError_triangle hK (hf.comp hu) hu contDiff_id
  compose := by
    intro f u hf hu he
    have hmap := mapsTo_of_cError_le hK hKB hu he
    have hreg : ContDiff ℝ r (f - id) := hf.sub contDiff_id
    have diff : f ∘ u - u = (f - id) ∘ u := rfl
    rw [cError, cError, diff]
    exact cNorm_comp_le hB hreg hu hmap (by norm_num : (1 : ℝ) ≤ 2)
      (fun _ h1 hi _ hx => norm_jet_le_two hK hu he h1 hi hx)
end ContNN.Moving
end
end

/-! # Steps.lean -/
section

/-!
# From a tangent approximation at each time to a common step size

This proves the compactness and small-error assertions of the common-step lemma.
The only approximation hypothesis concerns a spatial C^r norm of the
first derivative in the step length at a *single* time. No uniformity in
the choice of the trial product is assumed.
-/

noncomputable section
namespace ContNN.Moving
open scoped ContDiff
open Filter Topology Set

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The input to the common-step lemma, after approximating the infinitesimal generator. -/
def TangentSteps (ψ : ℝ → E ≃ E) (Γ : (E → E) → Prop) (r : ℕ) (B : Set E) : Prop :=
  ∀ s₀ ∈ Icc (0:ℝ) 1, ∀ η : ℝ, 0 < η → ∃ P : ℝ → E → E,
    (∀ h, Γ (P h)) ∧ P 0 = id ∧ ContDiff ℝ ∞ (Function.uncurry P) ∧
      cNorm r B (fun x => deriv (fun h => step (ψ s₀) (ψ (s₀+h)) (P h) x) 0) < η

section Derivatives
open ContactNN
variable {B : ℝ → E → F} {t : ℝ} {x : E}

/-- Commutation of a time derivative and all spatial derivatives.
Adapted from `spatial_n_deriv` in the original ContactCore. -/
theorem spatial_n_deriv (m : ℕ) {v : E → F}
    (h : ContDiffAt ℝ ∞ (Function.uncurry B) (t,x))
    (ode : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => B s y) (v y) t) :
    HasDerivAt (fun s => iteratedFDeriv ℝ m (B s) x) (iteratedFDeriv ℝ m v x) t := by
  induction m generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      ode.self_of_nhds
  | succ m ih =>
    have d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => fderiv ℝ (B s) y) (fderiv ℝ v y) t := by
      have h₂ : ContDiffAt ℝ 2 (Function.uncurry B) (t,x) :=
        h.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
      filter_upwards [ode.eventually_nhds, (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.tendsto.eventually
        (h₂.eventually (by simp))] with y hy hby
      exact mixed_spatial_diff hby hy
    have a := ih (smooth_at_spatial_diff h) d
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ a

/-- Smooth dependence of the spatial derivatives on both parameters. -/
theorem smooth_spatial_pair (m : ℕ) {A : (ℝ × ℝ) → E → F}
    (h : ContDiff ℝ ∞ (Function.uncurry A)) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => iteratedFDeriv ℝ m (A z.1) z.2) := by
  induction m generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp h
  | succ m ih =>
    have ha : ContDiff ℝ ∞ (Function.uncurry (fun q => fderiv ℝ (A q))) := by
      have k : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × E) × E => A p.1.1 p.2) :=
        h.comp (contDiff_fst.fst.prodMk contDiff_snd)
      exact ContDiff.fderiv (f := fun z : (ℝ × ℝ) × E => A z.1) (g := Prod.snd)
        k contDiff_snd (by simp)
    have a := ih ha
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp a

end Derivatives

variable {A : (ℝ × ℝ) → E → E} {r : ℕ} {B : Set E} {t η : ℝ}

/-- The derivative with respect to step length, the second parameter. -/
def slope (A : (ℝ × ℝ) → E → E) (q : ℝ × ℝ) (x : E) :=
  deriv (fun h => A (q.1,h) x) q.2

theorem smooth_slope (hA : ContDiff ℝ ∞ (Function.uncurry A)) :
    ContDiff ℝ ∞ (Function.uncurry (slope A)) := by
  have k : ContDiff ℝ ∞ (fun z : ((ℝ × ℝ) × E) × ℝ => A (z.1.1.1,z.2) z.1.2) :=
    hA.comp ((contDiff_fst.fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)
  have d := ContDiff.fderiv (f := fun z : (ℝ × ℝ) × E => fun h => A (z.1.1,h) z.2)
    (g := fun z => z.1.2) k (contDiff_fst.snd (n := ∞)) (by simp)
  exact d.clm_apply (contDiff_const (c := (1 : ℝ)))

theorem spatial_slope (hA : ContDiff ℝ ∞ (Function.uncurry A)) (i : ℕ) (s h : ℝ) (x : E) :
    HasDerivAt (fun a => iteratedFDeriv ℝ i (A (s,a)) x)
      (iteratedFDeriv ℝ i (slope A (s,h)) x) h := by
  have k : ContDiff ℝ ∞ (fun z : ℝ × E => A (s,z.1) z.2) :=
    hA.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  apply spatial_n_deriv (B := fun a => A (s,a)) i k.contDiffAt
  apply Eventually.of_forall
  intro y
  have e : ContDiff ℝ ∞ (fun a => A (s,a) y) := k.comp (contDiff_id.prodMk contDiff_const)
  exact (e.differentiable (by simp) h).hasDerivAt

/-- Compactness of B turns the strict bound at the center into a bound on
a product neighborhood in the two real variables, for all derivative orders through r. -/
theorem local_slope_bound (hB : IsCompact B) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (ht : cNorm r B (slope A (t,0)) < η) :
    ∃ U ∈ 𝓝 t, ∃ b : ℝ, 0 < b ∧ ∀ s ∈ U, ∀ a ∈ Ico (0:ℝ) b,
      ∀ i ≤ r, ∀ x ∈ B, ‖iteratedFDeriv ℝ i (slope A (s,a)) x‖ ≤ η := by
  let W := fun i : ℕ => {z : (ℝ × ℝ) × E | ‖iteratedFDeriv ℝ i (slope A z.1) z.2‖ < η}
  have ho : IsOpen (⋂ i ∈ Iic r, W i) := by
    apply (finite_Iic r).isOpen_biInter
    intro i hi
    exact isOpen_lt (smooth_spatial_pair i (smooth_slope hA)).continuous.norm continuous_const
  have hs : ContDiff ℝ ∞ (slope A (t,0)) :=
    (smooth_slope hA).comp (contDiff_const.prodMk contDiff_id)
  have hr : ContDiff ℝ r (slope A (t,0)) := hs.of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))
  have hcenter : {(t, (0 : ℝ))} ×ˢ B ⊆ ⋂ i ∈ Iic r, W i := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = (t,0) at hp
    subst p
    exact mem_iInter₂.mpr fun i hi => (norm_jet_le hB hr hi hx).trans_lt ht
  obtain ⟨V, D, hV, -, htV, hBD, hgood⟩ :=
    generalized_tube_lemma isCompact_singleton hB ho hcenter
  obtain ⟨U, hU, J, hJ, hsub⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds (htV (mem_singleton _)))
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hJ
  refine ⟨U, hU, b, hb, ?_⟩
  intro s hsU a ha i hi x hx
  have haJ : a ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
    exact ha.2)
  have hpoint : ((s,a),x) ∈ V ×ˢ D := ⟨hsub ⟨hsU,haJ⟩, hBD hx⟩
  have hsmall : ‖iteratedFDeriv ℝ i (slope A (s,a)) x‖ < η :=
    mem_iInter₂.mp (hgood hpoint) i hi
  exact hsmall.le

/-- Apply the mean value inequality to each spatial derivative. -/
theorem local_step_bound (hB : IsCompact B) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hz : ∀ s, A (s,0) = id) (hη : 0 < η) (ht : cNorm r B (slope A (t,0)) < η) :
    ∃ U ∈ 𝓝 t, ∃ b : ℝ, 0 < b ∧ ∀ s ∈ U, ∀ h ∈ Ioo (0:ℝ) b,
      cError r B (A (s,h)) id ≤ η * h := by
  obtain ⟨U,hU,b,hb,hv⟩ := local_slope_bound hB hA ht
  refine ⟨U,hU,b,hb,?_⟩
  intro s hs h hh
  apply cNorm_le (mul_pos hη hh.1).le
  intro i hi x hx
  have d := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := h) (f' := fun a => iteratedFDeriv ℝ i (slope A (s,a)) x)
    (fun a _ => (spatial_slope hA i s a x).hasDerivWithinAt)
    (fun a ha => hv s hs a ⟨ha.1, ha.2.trans hh.2⟩ i hi x hx)
    h (right_mem_Icc.mpr hh.1.le)
  rw [hz s, sub_zero] at d
  have hr : ContDiff ℝ ∞ (A (s,h)) := hA.comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ i (A (s,h)) := hr.of_le
    (WithTop.coe_le_coe.mpr (show (i : ℕ∞) ≤ ⊤ from le_top))
  have hneg : ContDiff ℝ i (-(id : E → E)) := contDiff_id.neg
  rw [sub_eq_add_neg, iteratedFDeriv_add_apply ha.contDiffAt hneg.contDiffAt,
    iteratedFDeriv_neg_apply, ← sub_eq_add_neg]
  exact d

variable {ψ : ℝ → E ≃ E} {Γ : (E → E) → Prop}

/-- Trial error in coordinates moving with ψ. -/
def trial (ψ : ℝ → E ≃ E) (P : ℝ → E → E) (q : ℝ × ℝ) :=
  step (ψ q.1) (ψ (q.1 + q.2)) (P q.2)

theorem smooth_trial (hψ : ContDiff ℝ ∞ (fun z : ℝ × E => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × E => (ψ z.1).symm z.2))
    {P : ℝ → E → E} (hp : ContDiff ℝ ∞ (Function.uncurry P)) :
    ContDiff ℝ ∞ (Function.uncurry (trial ψ P)) := by
  have a : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => ψ z.1.1 z.2) :=
    hψ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have b : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => P z.1.2 (ψ z.1.1 z.2)) :=
    hp.comp (contDiff_fst.snd.prodMk a)
  exact hψi.comp ((contDiff_fst.fst.add contDiff_fst.snd).prodMk b)

/-- A finite menu of trial families and a common step size. For each
starting time s the selected family works for *every* sufficiently small h. -/
theorem finite_trials (hB : IsCompact B)
    (hψ : ContDiff ℝ ∞ (fun z : ℝ × E => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × E => (ψ z.1).symm z.2))
    (ht : TangentSteps ψ Γ r B) (hη : 0 < η) :
    ∃ S : Set (ℝ → E → E), S.Finite ∧ ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∃ P ∈ S, ∀ h ∈ Ioo (0:ℝ) h₀,
        Γ (P h) ∧ ContDiff ℝ r (trial ψ P (s,h)) ∧
          cError r B (trial ψ P (s,h)) id ≤ η * h := by
  have hlocal : ∀ t ∈ Icc (0:ℝ) 1, ∃ P : ℝ → E → E, ∃ U ∈ 𝓝 t,
      ∃ b : ℝ, 0 < b ∧ ∀ s ∈ U, ∀ h ∈ Ioo (0:ℝ) b, Γ (P h) ∧
        ContDiff ℝ r (trial ψ P (s,h)) ∧ cError r B (trial ψ P (s,h)) id ≤ η * h := by
    intro t htime
    obtain ⟨P,hΓ,hz,hp,herr⟩ := ht t htime η hη
    have hA := smooth_trial hψ hψi hp
    have hz' : ∀ s, trial ψ P (s,0) = id := by
      intro s
      funext x
      simp [trial,step,hz]
    obtain ⟨U,hU,b,hb,hgood⟩ := local_step_bound hB hA hz' hη
      (show cNorm r B (slope (trial ψ P) (t,0)) < η from herr)
    refine ⟨P,U,hU,b,hb,?_⟩
    intro s hs h hh
    have hreg : ContDiff ℝ ∞ (trial ψ P (s,h)) :=
      hA.comp (contDiff_const.prodMk contDiff_id)
    exact ⟨hΓ h,hreg.of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top)),hgood s hs h hh⟩
  choose! P U hU b hb hgood using hlocal
  obtain ⟨T,hT,hcover⟩ := isCompact_Icc.elim_nhds_subcover U hU
  obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (hcover (left_mem_Icc.mpr zero_le_one))
  obtain ⟨j,hj,hmin⟩ := T.exists_min_image b ⟨i,hi⟩
  refine ⟨P '' (T : Set ℝ), T.finite_toSet.image P, b j, hb j (hT j hj), ?_⟩
  intro s hs
  obtain ⟨t,htT,hst⟩ := mem_iUnion₂.mp (hcover hs)
  refine ⟨P t, ⟨t,htT,rfl⟩, ?_⟩
  intro h hh
  exact hgood t (hT t htT) s hst h ⟨hh.1, hh.2.trans_le (hmin t htT)⟩

/-- Analytic one-step estimate in the form used by the iteration. -/
theorem smallSteps_of_tangent (hB : IsCompact B)
    (hψ : ContDiff ℝ ∞ (fun z : ℝ × E => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × E => (ψ z.1).symm z.2))
    (ht : TangentSteps ψ Γ r B) : SmallSteps ψ Γ (ContDiff ℝ r) (cError r B) := by
  intro η hη
  obtain ⟨S,-,h₀,hpos,hchoice⟩ := finite_trials hB hψ hψi ht hη
  refine ⟨h₀,hpos,?_⟩
  intro s h hs hh hh₀ htime
  obtain ⟨P,-,hP⟩ := hchoice s ⟨hs,(le_add_of_nonneg_right hh.le).trans htime⟩
  exact ⟨P h,hP h ⟨hh,hh₀⟩⟩

end ContNN.Moving
end
end

/-! # Endpoint.lean -/
section

/-!
# Approximation of an isotopy from tangent approximations

The same product approximates the endpoint and, after applying the inverse
endpoint map, the identity. The hypothesis `TangentSteps` only concerns
the derivative in the step length at zero. This file does not assume
the existence of a flow for a sum of model vector fields.
-/

noncomputable section
namespace ContactNN
open ContNN.Moving
open scoped ContDiff
open Filter Topology

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

section Compact

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set E} {r j : ℕ} {f g : E → F} {x : E}

/-- Convert the compact seminorm to pointwise estimates of all derivatives. -/
theorem jet_dist_eq (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (hj : j ≤ r) (x : E) :
    dist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x) =
      ‖iteratedFDeriv ℝ j (f - g) x‖ := by
  have hu : ContDiff ℝ j (-g) := (hg.of_le (Nat.cast_le.mpr hj)).neg
  rw [dist_eq_norm, sub_eq_add_neg f g, iteratedFDeriv_add_apply
    (hf.of_le (Nat.cast_le.mpr hj)).contDiffAt hu.contDiffAt, iteratedFDeriv_neg_apply,
    ← sub_eq_add_neg]

theorem jet_dist_le_error (hK : IsCompact K) (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g)
    (hj : j ≤ r) (hx : x ∈ K) :
    dist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x) ≤ cError r K f g := by
  rw [jet_dist_eq hf hg hj]
  have hreg : ContDiff ℝ r (f-g) := hf.sub hg
  exact norm_jet_le hK hreg hj hx

/-- Postcomposition by a fixed C^r map is continuous at the identity in
the compact C^r seminorm. A violating sequence would admit a convergent
subsequence of offending points, contradicting convergence of the jets. -/
theorem post_identity (hK : IsCompact K) (hf : ContDiff ℝ r f) (ε : ℝ) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : E → E, ContDiff ℝ r u → cError r K u id < ρ →
      cError r K (f ∘ u) f < ε := by
  by_contra! no
  choose u hu eu bad using fun n : ℕ => no (1 / (n + 1 : ℝ)) (by positivity)
  have violation : ∀ n, ∃ x ∈ K, ∃ j ≤ r, ε/2 ≤
      dist (iteratedFDeriv ℝ j (f ∘ u n) x) (iteratedFDeriv ℝ j f x) := by
    intro n
    by_contra! good
    have hle : cError r K (f ∘ u n) f ≤ ε/2 := by
      apply cNorm_le (half_pos he).le
      intro j hj x hx
      rw [← jet_dist_eq (hf.comp (hu n)) hf hj]
      exact (good x hx j hj).le
    exact (bad n).not_gt (hle.trans_lt (half_lt_self he))
  choose x hx j hj hbad using violation
  obtain ⟨a,_,k,hk,ha⟩ := hK.tendsto_subseq hx
  have hlim : Follows7 r (x ∘ k) a (u ∘ k) id := by
    refine Follows7.small (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop)
      ha contDiff_id (fun n => hu (k n)) ?_
    intro n i hi
    exact (jet_dist_le_error hK (hu (k n)) contDiff_id hi (hx (k n))).trans_lt (eu (k n))
  obtain ⟨n,hn⟩ := (close_eventually ha (hlim.post hf) (half_pos he)).exists
  exact (hbad (k n)).not_gt (hn _ (hj (k n)))

end Compact

section Endpoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Γ : (E → E) → Prop} {r : ℕ} {ψ : ℝ → E ≃ E}

/-- Both estimates hold for the same word, at any time in the unit interval. -/
theorem normalized_approx_of_tangent
    (hi : Γ id) (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g))
    (h0 : ψ 0 = Equiv.refl E)
    (hψ : ContDiff ℝ ∞ (fun z : ℝ × E => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × E => (ψ z.1).symm z.2))
    (ht : ∀ B : Set E, IsCompact B → TangentSteps ψ Γ r B)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (K : Set E) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∃ W : E → E, Γ W ∧ ContDiff ℝ r W ∧ cError r K W (ψ τ) < ε ∧
      cError r K ((ψ τ).symm ∘ W) id < ε := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  let B := Metric.closedBall (0:E) (1 + R)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hKB : ∀ x ∈ K, Metric.closedBall x 1 ⊆ B := by
    intro x hx y hy
    exact Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans (add_le_add
      (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp (hR hx))))
  have data := cErrorData r hK hB hKB
  have hs := smallSteps_of_tangent hB hψ hψi (ht B hB)
  have hreg : ContDiff ℝ ∞ (ψ τ) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hfr : ContDiff ℝ r (ψ τ) :=
    hreg.of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))
  rcases hτ.eq_or_lt with heq | hpos
  · subst τ
    rw [h0]
    exact ⟨id,hi,contDiff_id,data.zero.trans_lt he,data.zero.trans_lt he⟩
  obtain ⟨ρ,hρ,hpost⟩ := post_identity hK hfr ε he
  let δ := min 1 (min (ρ/2) (ε/2))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hρ) (half_pos he))
  have hδρ : δ < ρ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hδε : δ < ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self he)
  obtain ⟨u,hu,err,hw⟩ := word_in_moving_frame (fun t => ψ (τ*t))
    (by simpa only [mul_zero] using h0) hi hc data
    (smallSteps_rescale hs hpos hτ1) hδ (min_le_left _ _)
  simp only [mul_one] at hw
  refine ⟨(ψ τ) ∘ u, hw, hfr.comp hu, hpost u hu (err.trans_lt hδρ), ?_⟩
  have cancel : (ψ τ).symm ∘ ((ψ τ) ∘ u) = u := funext fun x => (ψ τ).symm_apply_apply (u x)
  rw [cancel]
  exact err.trans_lt hδε

/-- Compact C^r approximation at a specified time. -/
theorem near_of_tangent_at
    (hi : Γ id) (hc : ∀ f g, Γ f → Γ g → Γ (f ∘ g))
    (h0 : ψ 0 = Equiv.refl E)
    (hψ : ContDiff ℝ ∞ (fun z : ℝ × E => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × E => (ψ z.1).symm z.2))
    (ht : ∀ B : Set E, IsCompact B → TangentSteps ψ Γ r B)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Near r Γ (ψ τ) := by
  have hreg : ContDiff ℝ ∞ (ψ τ) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hfr : ContDiff ℝ r (ψ τ) :=
    hreg.of_le (WithTop.coe_le_coe.mpr (show (r : ℕ∞) ≤ ⊤ from le_top))
  intro K hK ε he
  obtain ⟨W,hW,hw,err,-⟩ :=
    normalized_approx_of_tangent hi hc h0 hψ hψi ht hτ hτ1 K hK ε he
  exact ⟨W,hW,fun x hx i hi => (jet_dist_le_error hK hw hfr hi hx).trans_lt err⟩

end Endpoint

/-- Endpoint approximation in contact phase space, with the model group Γ. -/
theorem approx_of_tangent {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {ψ : ℝ → Phase ι ≃ Phase ι}
    (h0 : ψ 0 = Equiv.refl _)
    (hψ : ContDiff ℝ ∞ (fun z : ℝ × Phase ι => ψ z.1 z.2))
    (hψi : ContDiff ℝ ∞ (fun z : ℝ × Phase ι => (ψ z.1).symm z.2))
    (ht : ∀ B : Set (Phase ι), IsCompact B → TangentSteps ψ Gamma r B) :
    Near r Gamma (ψ 1) :=
  near_of_tangent_at Gamma.id (fun _ _ => Gamma.comp) h0 hψ hψi ht zero_le_one le_rfl

end ContactNN
end
end

/-! # Tangent.lean -/
section

/-!
# The infinitesimal error of a trial product

The first-step and endpoint arguments use the first jet of each Hamiltonian, followed by the
derivative of the inverse isotopy in space and time. Taking the **joint**
derivative makes the cancellation a direct consequence of the chain rule.
The coordinate expression for the field is adapted from ContactCore.
-/

noncomputable section
namespace ContactNN
open scoped ContDiff
open Filter Topology ContNN.Moving

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

private def fieldJet7 (w : Phase ι × ℝ × (Phase ι →L[ℝ] ℝ)) : Phase ι :=
  let q : Vec ι := fun i => w.2.2 (Pi.single i 1,0,0)
  let p : Vec ι := fun i => w.2.2 (0,Pi.single i 1,0)
  (-p,q + w.2.2 reeb • w.1.2.1, w.2.1 - pairing w.1.2.1 p)

private theorem fieldJet7_smooth :
    ContDiff ℝ r (fieldJet7 (ι := ι)) := by
  have h : ContDiff ℝ r (id : (Phase ι × ℝ × (Phase ι →L[ℝ] ℝ)) → _) := contDiff_id
  have q : ContDiff ℝ r (fun w : Phase ι × ℝ × (Phase ι →L[ℝ] ℝ) =>
      fun i : ι => w.2.2 (Pi.single i 1,0,0)) :=
    contDiff_pi.mpr fun _ => h.snd.snd.clm_apply contDiff_const
  have p : ContDiff ℝ r (fun w : Phase ι × ℝ × (Phase ι →L[ℝ] ℝ) =>
      fun i : ι => w.2.2 (0,Pi.single i 1,0)) :=
    contDiff_pi.mpr fun _ => h.snd.snd.clm_apply contDiff_const
  exact (p.neg.prodMk ((q.add ((h.snd.snd.clm_apply contDiff_const).smul
    h.fst.snd.fst)).prodMk (h.snd.fst.sub (ContDiff.sum fun i _ =>
      (contDiff_pi.mp h.fst.snd.fst i).mul (contDiff_pi.mp p i)))))

private theorem fieldJet7_eq {P : Ham ι} (h : ContDiff ℝ ∞ P) (x : Phase ι) :
    fieldJet7 (x,P x,fderiv ℝ P x) = field P x := by
  have d := h.differentiable (by simp)
  have q := funext (h7_dq P d x)
  have p := funext (h7_dp P d x)
  simp only [fieldJet7,field,eulerP,pairing,q,p,h7_dz P d]

/-- C^(r+1) convergence of Hamiltonians gives C^r convergence of their fields. -/
theorem JetLimit.fields {G : ℕ → Ham ι} {H : Ham ι} (h : JetLimit (r+1) G H)
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hH : ContDiff ℝ ∞ H) :
    JetLimit r (fun n => field (G n)) (field H) := by
  intro k hk x a hx
  have b := h k hk x a hx
  have i : Follows7 r x a (fun _ => id) id := .fixed hx contDiff_id
  have l := (i.pair (b.lower.pair b.diff)).post fieldJet7_smooth
  simpa only [Function.comp_def, id, fieldJet7_eq hH, fieldJet7_eq (hG _)] using l

section Inverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ψ : ℝ → E ≃ E} {s : ℝ} {V : E → E}

/-- The inverse family's differential at (s,y), on the vector (1,v). -/
def inverseJet (ψ : ℝ → E ≃ E) (s : ℝ) (z : E × E) : E :=
  fderiv ℝ (fun p : ℝ × E => (ψ p.1).symm p.2) (s,z.1) (1,z.2)

lemma inverseJet_smooth (s : ℝ)
    (hinv : ContDiff ℝ ∞ (fun p : ℝ × E => (ψ p.1).symm p.2)) :
    ContDiff ℝ ∞ (inverseJet ψ s) :=
  ((hinv.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_fst)).clm_apply
    (contDiff_const.prodMk contDiff_snd)

/-- The true path has zero derivative after applying its own moving inverse. -/
lemma inverseJet_cancel
    (hinv : ContDiff ℝ ∞ (fun p : ℝ × E => (ψ p.1).symm p.2))
    (hgen : ∀ x, HasDerivAt (fun t => ψ t x) (V (ψ s x)) s) (x : E) :
    inverseJet ψ s (ψ s x, V (ψ s x)) = 0 := by
  have d := (hasDerivAt_id' s).prodMk (hgen x)
  have a := ((hinv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s d
  have c : HasDerivAt (fun t => (ψ t).symm (ψ t x)) (0 : E) s := by
    simpa only [Equiv.symm_apply_apply] using hasDerivAt_const s x
  exact a.unique c

lemma trial_deriv (s : ℝ)
    (hinv : ContDiff ℝ ∞ (fun p : ℝ × E => (ψ p.1).symm p.2))
    (P : ℝ → E → E) (h0 : P 0 = id)
    (hP : ∀ y, HasDerivAt (fun h => P h y) (V y) 0) (x : E) :
    deriv (fun h => step (ψ s) (ψ (s+h)) (P h) x) 0 = inverseJet ψ s (ψ s x, V (ψ s x)) := by
  have d := ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (hP (ψ s x))
  have a := ((hinv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 d
  simpa only [Function.comp_def, step, inverseJet, h0, id, add_zero] using a.deriv

end Inverse

/-- One approximation of the Hamiltonian works for every trial product
with that infinitesimal generator at h=0. In particular this does not
require differentiating a sequence of inverse maps. -/
theorem tangent {ψ : ℝ → Phase ι ≃ Phase ι} {s : ℝ} {H : Ham ι} {M : Ham ι → Prop}
    {B : Set (Phase ι)} {ε : ℝ}
    (hinv : ContDiff ℝ ∞ (fun p : ℝ × Phase ι => (ψ p.1).symm p.2))
    (hs : ContDiff ℝ ∞ (ψ s : MapE ι))
    (hH : ContDiff ℝ ∞ H)
    (hgen : ∀ x, HasDerivAt (fun t => ψ t x) (field H (ψ s x)) s)
    (hM : ∀ g, M g → ContDiff ℝ ∞ g)
    (hnear : Near (r+1) M H) (hB : IsCompact B) (hε : 0 < ε) :
    ∃ g, M g ∧ ∀ P : ℝ → MapE ι, P 0 = id →
    (∀ y, HasDerivAt (fun h => P h y) (field g y) 0) →
    cNorm r B (fun x => deriv (fun h => step (ψ s) (ψ (s+h)) (P h) x) 0) < ε := by
  obtain ⟨G,hG,hL⟩ := hnear.sequence (hH.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun g hg => (hM g hg).of_le (WithTop.coe_le_coe.mpr le_top))
  have hF := hL.fields (fun n => hM _ (hG n)) hH
  let L (g : Ham ι) : MapE ι :=
    fun x => inverseJet ψ s (ψ s x,field g (ψ s x))
  have limit : JetLimit r (fun n => L (G n)) (L H) := by
    intro k hk x a hx
    have p : Follows7 r x a (fun _ => (ψ s : MapE ι)) (ψ s) :=
      .fixed hx (hs.of_le (WithTop.coe_le_coe.mpr le_top))
    have q := p.comp (hF k hk _ _ p.val)
    exact (p.pair q).post ((inverseJet_smooth s hinv).of_le (WithTop.coe_le_coe.mpr le_top))
  have zero : L H = 0 := funext (inverseJet_cancel hinv hgen)
  rw [zero] at limit
  have nearzero : Near r (fun f => ∃ g, M g ∧ L g = f) (0 : MapE ι) :=
    limit.near (fun n => ⟨G n,hG n,rfl⟩)
  obtain ⟨_, ⟨g,hg,rfl⟩, hclose⟩ := nearzero B hB _ (half_pos hε)
  refine ⟨g,hg,fun P h0 hP => ?_⟩
  have heq : (fun x => deriv (fun h => step (ψ s) (ψ (s+h)) (P h) x) 0) = L g :=
    funext (trial_deriv s hinv P h0 hP)
  rw [heq]
  refine lt_of_le_of_lt (cNorm_le (half_pos hε).le ?_) (half_lt_self hε)
  intro j hj x hx
  have d := hclose x hx j hj
  change dist _ (iteratedFDeriv ℝ j (fun _ : Phase ι => (0 : Phase ι)) x) < _ at d
  rw [iteratedFDeriv_zero_fun, Pi.zero_apply, dist_zero_right] at d
  exact d.le

end ContactNN
end
end

/-! # Nine.lean -/
section

/-!
# Width-one realization of the auxiliary group

The indexed predicate counts the layers in a representation. Distinct
representations of one map may have different lengths.
-/
noncomputable section
open Filter Topology ContNN.Neural
namespace ContactNN
set_option maxHeartbeats 600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

inductive SizedOne (σ : ℝ → ℝ) : ℕ → MapE ι → Prop
  | A (c a : ℝ) (w : Vec ι) (b : ℝ) : SizedOne σ 1 (affine (ridge σ c a w b) 0)
  | B (c a : ℝ) (w : Vec ι) (b : ℝ) :
      SizedOne σ 1 (unlegendre ∘ affine 0 (ridge σ c a w b) ∘ legendre)
  | comp {m n : ℕ} {G F} :
      SizedOne σ m G → SizedOne σ n F → SizedOne σ (m+n) (G ∘ F)

variable {σ : ℝ → ℝ} {r m n : ℕ} {G F : MapE ι}

theorem SizedOne.one (h : SizedOne σ m F) : One σ F := by
  induction h with
  | A c a w b => exact .A c a w b
  | B c a w b => exact .B c a w b
  | comp _ _ h₁ h₂ => exact .comp h₁ h₂

def Realizable (σ : ℝ → ℝ) (r m : ℕ) (F : MapE ι) :=
  ∃ u : ℕ → MapE ι, (∀ n, SizedOne σ m (u n)) ∧ JetLimit r u F

theorem Realizable.near (h : Realizable σ r m F) : Near r (SizedOne σ m) F := by
  obtain ⟨u,hu,hl⟩ := h
  exact hl.near hu

theorem Realizable.comp (h : Realizable σ r m G) (k : Realizable σ r n F) :
    Realizable σ r (m+n) (G ∘ F) := by
  obtain ⟨u,hu,hl⟩ := h
  obtain ⟨v,hv,hl'⟩ := k
  exact ⟨_, fun i => (hu i).comp (hv i), hl'.comp hl⟩

private def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem step_tendsto : Tendsto step atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
  change step n ≠ 0
  unfold step
  positivity


theorem D_realizable (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) (w : Vec ι) : Realizable σ r 1 (D w) := by
  have hs : ContDiff ℝ (↑(r+1 : ℕ)) σ := by simpa using hσ
  obtain ⟨c,hc,_⟩ := exists_center hs (by omega) hna
  refine ⟨fun n => affine (fun y => linear σ c (step n) (pairing w y)) 0, ?_, ?_⟩
  · intro n
    have e := piece_ridge σ c (step n) (step n * deriv σ c)⁻¹ 1 w
    simp only [one_mul] at e
    simp only [linear, e]
    exact .A _ _ _ _
  · intro k hk x p hx
    have hq := (continuous_fst.tendsto p).comp hx
    have hl := linear_follows hs (by omega) hc w (step_tendsto.comp hk) hq
    have hz : ContDiff ℝ (↑(r+1 : ℕ)) (0 : Vec ι → ℝ) := contDiff_const
    have H := affine_limit7 (r := r) hx hl (Follows7.fixed hq hz)
    exact H

theorem Q_realizable (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) (w : Vec ι) (a : ℝ) : Realizable σ r 2 (Q w a) := by
  have hs : ContDiff ℝ (↑(r+1 : ℕ)) σ := by simpa using hσ
  obtain ⟨c,_,hc⟩ := exists_center hs (by omega) hna
  refine ⟨fun n => liftMap true 0 (fun y => (-a/2) * square σ c (step n) (pairing w y)), ?_, ?_⟩
  · intro n
    let d := step n
    let b := (d^2 * iteratedDeriv 2 σ c)⁻¹
    let u (e : ℝ) : Vec ι → ℝ := fun x => (-a/2) * piece σ c e b (pairing w x)
    have he : (fun x => (-a/2) * square σ c (step n) (pairing w x)) = u d + u (-d) := by
      funext x
      simp only [u, b, d, square, Pi.add_apply, mul_add]
    have hu (e : ℝ) : Differentiable ℝ (u e) := by
      have h : ContDiff ℝ (↑(r+1 : ℕ)) (u e) :=
        contDiff_const.mul ((piece_regular hs c e b).comp (pairing_regular w))
      exact h.differentiable (by simp)
    have ho (e : ℝ) : SizedOne σ 1 (unlegendre ∘ affine 0 (u e) ∘ legendre) := by
      unfold u
      rw [piece_ridge]
      exact .B _ _ _ _
    simp only [liftMap, if_true, he, compose_B (hu d) (hu (-d))]
    exact .comp (ho d) (ho (-d))
  · intro k hk x p hx
    have hq := ((continuous_fst.comp continuous_snd).tendsto p).comp hx
    have hl := square_follows hs (by omega) hc w (-a/2) (step_tendsto.comp hk) hq
    have hz : ContDiff ℝ (↑(r+1 : ℕ)) (0 : Vec ι → ℝ) := contDiff_const
    have H := lift_limit7 (r := r) true hx (Follows7.fixed hq hz) hl
    exact H

theorem R_realizable (σ : ℝ → ℝ) (r : ℕ) (h : ℝ) :
    Realizable σ r 1 (R (ι := ι) h) := by
  refine ⟨fun _ => R h, ?_, ?_⟩
  · intro _
    have he : (fun _ : Vec ι => h) = ridge σ h 0 0 0 := by funext x; simp [ridge]
    unfold R
    rw [he]
    exact .B _ _ _ _
  · intro k hk x p hx
    have hq := ((continuous_fst.comp continuous_snd).tendsto p).comp hx
    have hz : ContDiff ℝ (↑(r+1 : ℕ)) (0 : Vec ι → ℝ) := contDiff_const
    have ht : ContDiff ℝ (↑(r+1 : ℕ)) (fun _ : Vec ι => h) := contDiff_const
    exact lift_limit7 (r := r) true hx (Follows7.fixed hq hz) (Follows7.fixed hq ht)

theorem id_realizable (σ : ℝ → ℝ) (r : ℕ) :
    Realizable σ r 1 (id : MapE ι) := by
  have he : R (ι := ι) 0 = id := by
    have hg (x : Vec ι) : grad 0 x = 0 := by funext i; simp [grad]
    funext y
    rcases y with ⟨q,p,z⟩
    unfold R
    change liftMap true 0 0 (q,p,z) = _
    rw [pLayerFormula]
    simp [hg]
  rw [← he]
  exact R_realizable _ _ _

/-- One conjugated translation, with the inverse word written out. -/
theorem nine (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ) (hna : Nonaffine σ)
    (v w b : Vec ι) (a h : ℝ) :
    Realizable σ r 9
      ((D (-w) ∘ Q b (-a) ∘ D v) ∘ R h ∘ (D (-v) ∘ Q b a ∘ D w)) := by
  have hd := D_realizable (ι := ι) hr hσ hna
  have hq := Q_realizable (ι := ι) hr hσ hna b
  exact ((hd (-w)).comp ((hq (-a)).comp (hd v))).comp
    ((R_realizable _ _ _).comp ((hd (-v)).comp ((hq a).comp (hd w))))

/-- Approximation through order r of every finite model word by a
sequence of fixed architecture length. -/
theorem gamma_realizable (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) (hw : Gamma F) : ∃ m, Realizable σ r m F := by
  induction hw with
  | D w => exact ⟨1,D_realizable hr hσ hna w⟩
  | Q b a => exact ⟨2,Q_realizable hr hσ hna b a⟩
  | R h => exact ⟨1,R_realizable σ r h⟩
  | id => exact ⟨1,id_realizable σ r⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨m,hm⟩ := ih₁
    obtain ⟨n,hn⟩ := ih₂
    exact ⟨m+n,hm.comp hn⟩

/-- Realization of a finite composition, on every compact set. -/
theorem gamma_near (hr : 1 ≤ r) (hσ : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) (hw : Gamma F) : Near r (One σ) F := by
  obtain ⟨_,h⟩ := gamma_realizable hr hσ hna hw
  exact h.near.mono fun _ hu => hu.one

end ContactNN
end
end

/-! # ContNN.lean -/
section

/-!
# From endpoint approximation to both network classes

The main result in this module uses Fréchet norms. The coordinate version
on bounded sets is given separately. The results below take no hypotheses
on density, splitting of flows, or neural realization.
-/
noncomputable section
namespace ContactNN
open scoped ContDiff
open ContNN.Moving
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {F : MapE ι}
  {σ : ℝ → ℝ}

theorem exponential_density (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) : ExpDense E k :=
  fun _ hf => ContNN.Density.smooth k hf

omit [DecidableEq ι] in
theorem model_density [Nonempty ι] (k : ℕ) {H : Ham ι} (h : ContDiff ℝ ∞ H) :
    InS k H :=
  span_dense_of_exp (exponential_density _ _) (exponential_density _ _) h

/-- First approximation by Γ. The path and inverse are
smooth for all real times, as provided by the dilation construction. -/
theorem endpoint_gamma [Nonempty ι] (r : ℕ) {θ : ℝ → MapE ι}
    (p : PathTo false F θ) : Near r Gamma F := by
  obtain ⟨inv,si,hi⟩ := full_inverse7 (θ := θ) p.1 (fun t => (p.2.2.2 t).1)
  let ψ : ℝ → Phase ι ≃ Phase ι := fun t => ⟨θ t,inv t,(hi t).1,(hi t).2⟩
  have z : ψ 0 = Equiv.refl _ := Equiv.ext (congrFun p.2.1)
  have sm : ContDiff ℝ ∞ (fun z : ℝ × Phase ι => ψ z.1 z.2) := p.1
  have smi : ContDiff ℝ ∞ (fun z : ℝ × Phase ι => (ψ z.1).symm z.2) := si
  obtain ⟨H,_,reg,gen⟩ := smooth_generator7 p
  rw [← p.2.2.1]
  apply approx_of_tangent z sm smi
  intro B hb s _ η he
  have ds : ContDiff ℝ ∞ (ψ s : MapE ι) := (p.2.2.2 s).1.1
  obtain ⟨g,hg,small⟩ := tangent (ψ := ψ) (M := (· ∈ Hspan ι)) (s := s) (r := r)
    smi ds (reg s).1 (gen s) (fun _ h => span_sm h) (model_density _ (reg s).1) hb he
  obtain ⟨P,hP,hz,sp,dp⟩ := realizes_span model_realizes hg
  exact ⟨P,hP,hz,sp,small P hz dp⟩

theorem endpoint_one [Nonempty ι] (hr : 1 ≤ r) (hs : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) {θ : ℝ → MapE ι} (p : PathTo false F θ) :
    Near r (One σ) F :=
  (endpoint_gamma r p).trans (fun _ hw => gamma_near hr hs hna hw)

def Positive (F : MapE ι) : Prop :=
  ∃ factor : Phase ι → ℝ, (∀ x, 0 < factor x) ∧ ∀ x v, pull F x v = factor x * alpha x v

omit [DecidableEq ι] in
theorem positive_iff : Positive F ↔ Contact false F := by
  constructor
  · rintro ⟨a,ha,e⟩ x
    exact ⟨a x,ha x,by simp,e x⟩
  intro h
  choose a ha _ e using h
  exact ⟨a,ha,e⟩

/- The kernel and coorientation formulation. -/
omit [DecidableEq ι] in
theorem positive_iff_kernel : Positive F ↔ ∀ x, 0 < pull F x reeb ∧
    ∀ v, (pull F x v = 0 ↔ alpha x v = 0) := by
  constructor
  · rintro ⟨a,ha,h⟩ x
    exact ⟨by rw [h,alpha_reeb,mul_one]; exact ha x,fun v => by
      rw [h,mul_eq_zero]; simp [(ha x).ne']⟩
  intro h
  refine ⟨fun x => pull F x reeb,fun x => (h x).1,fun x v => ?_⟩
  have hz : alpha x (v - alpha x v • reeb) = 0 := by simp [alpha,reeb]
  have eq := ((h x).2 _).mpr hz
  have sub (p a b : Phase ι) (t : ℝ) :
      alpha p (a - t • b) = alpha p a - t * alpha p b := by
    simp only [alpha,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,pairing,
      Pi.sub_apply,Pi.smul_apply,mul_sub,Finset.sum_sub_distrib,mul_left_comm t,
      Finset.mul_sum]
    ring
  unfold pull at eq ⊢
  rw [map_sub,map_smul,sub,sub_eq_zero] at eq
  rw [eq,mul_comm]

def DiffeoAtOrder (r : ℕ) (F : MapE ι) : Prop :=
  ContDiff ℝ r F ∧ ∃ G : MapE ι, ContDiff ℝ r G ∧ Function.LeftInverse G F ∧
    Function.RightInverse G F

theorem network_contact (hr : 1 ≤ r) (hs : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hn : Net false σ F) : DiffeoAtOrder r F ∧ Positive F :=
  ⟨L12 hs hn,positive_iff.mpr (L1 hr hs hn).2⟩

/-- The three implications of the third proof, with no approximation hypotheses. -/
theorem universal [Nonempty ι] (hr : 1 ≤ r) (hs : ContDiff ℝ (r+1 : WithTop ℕ∞) σ)
    (hna : Nonaffine σ) (df : Diffeo F) :
    (Positive F ↔ Near r (One σ) F) ∧ (Positive F ↔ Near r (Net false σ) F) := by
  have suff (h : Positive F) : Near r (One σ) F := by
    obtain ⟨θ,p⟩ := L42 df (positive_iff.mp h)
    exact endpoint_one hr hs hna p
  have inc (h : Near r (One σ) F) : Near r (Net false σ) F := h.mono (fun _ g => g.full)
  have nec (h : Near r (Net false σ) F) : Positive F :=
    positive_iff.mpr (necessary_near hr hs df h)
  exact ⟨⟨suff,fun h => nec (inc h)⟩,⟨fun h => inc (suff h),nec⟩⟩
end ContactNN
end
end

/-! # PaperLength.lean -/
section

noncomputable section
namespace ContactNN

/-- The Euclidean length of the full coordinate vector, including the last coordinate. -/
def paperLength {n : ℕ} (p : Phase (Fin n)) : ℝ :=
  Real.sqrt ((∑ i, (p.1 i)^2) + (∑ i, (p.2.1 i)^2) + p.2.2^2)

/-- Comparing Euclidean length with the product norm, also when the two blocks are empty. -/
theorem paperLength_bounds {n : ℕ} (p : Phase (Fin n)) :
    ‖p‖ ≤ paperLength p ∧ paperLength p ≤ (2 * (n : ℝ) + 1) * ‖p‖ := by
  unfold paperLength
  constructor
  · have block (v : Vec (Fin n)) {s : ℝ} (hs : (∑ i, (v i)^2) ≤ s) :
        ‖v‖ ≤ Real.sqrt s := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs, sq_abs]
      exact (Finset.single_le_sum (f := fun j => (v j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
    have hx : 0 ≤ ∑ i, (p.1 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy : 0 ≤ ∑ i, (p.2.1 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Prod.norm_def p, Prod.norm_def p.2]
    refine max_le (block _ ?_) (max_le (block _ ?_) ?_)
    · exact (le_add_of_nonneg_right hy).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right (sq_nonneg _))
    · apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (add_nonneg hx hy)
  · have scalar (t : ℝ) (ht : ‖t‖ ≤ ‖p‖) : t^2 ≤ ‖p‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg t) (norm_nonneg p)).mpr ht
    have block (v : Vec (Fin n)) (hv : ‖v‖ ≤ ‖p‖) :
        (∑ i, (v i)^2) ≤ (n : ℝ) * ‖p‖^2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun i => (v i)^2) (‖p‖^2)
          (fun i _ => scalar _ ((norm_le_pi_norm v i).trans hv))
    have hx : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def p]; exact le_max_left _ _
    have hp : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def p]; exact le_max_right _ _
    rw [Prod.norm_def p.2] at hp
    obtain ⟨hy, hz⟩ := max_le_iff.mp hp
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ (n : ℝ) * ‖p‖^2 + n * ‖p‖^2 + ‖p‖^2 :=
        add_le_add (add_le_add (block _ hx) (block _ hy)) (scalar _ hz)
      _ = (2 * (n : ℝ) + 1) * ‖p‖^2 := by ring
      _ ≤ ((2 * (n : ℝ) + 1) * ‖p‖)^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by decide)) (sq_nonneg _)

end ContactNN
end
end

/-! # Paper.lean -/
section

noncomputable section
namespace ContactNN
open scoped ContDiff

def Uniform {n : ℕ} (r : ℕ) (C : MapE (Fin n) → Prop) (F : MapE (Fin n)) : Prop :=
  ∀ K : Set (Phase (Fin n)), Bornology.IsBounded K → ∀ ε : ℝ, 0 < ε →
    ∃ G, C G ∧ ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧ ∀ x ∈ K, ∀ j ≤ r,
      ∀ a : Fin j → Fin n ⊕ Fin n ⊕ Unit,
        paperLength (orderedPartial (phaseBasis (Fin n)) G j a x -
          orderedPartial (phaseBasis (Fin n)) F j a x) ≤ b

theorem near_iff_uniform {n r : ℕ} {C : MapE (Fin n) → Prop} {F : MapE (Fin n)}
    (hf : ContDiff ℝ r F) (hc : ∀ G, C G → ContDiff ℝ r G) :
    Near r C F ↔ Uniform r C F := by
  rw [near_iff_standard_partials hf hc]
  constructor
  · intro h K hK ε he
    let d := 2 * (n : ℝ) + 1
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨G,hG,u⟩ := h K hK (ε / 2 / d) (div_pos (half_pos he) hd)
    refine ⟨G,hG,ε/2,(half_pos he).le,half_lt_self he,fun x hx j hj a => ?_⟩
    apply (paperLength_bounds _).2.trans
    have e := u x hx j hj a
    rw [dist_eq_norm] at e
    rw [mul_comm]
    exact ((lt_div_iff₀ hd).mp e).le
  · intro h K hK ε he
    obtain ⟨G,hG,b,_,hb,u⟩ := h K hK ε he
    refine ⟨G,hG,fun x hx j hj a => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((paperLength_bounds _).1.trans (u x hx j hj a)) hb

theorem paperTheorem (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (σ : ℝ → ℝ) (hs : ContDiff ℝ (r+1 : WithTop ℕ∞) σ) (hna : Nonaffine σ) :
    (∀ G : MapE (Fin n), Net false σ G → DiffeoAtOrder r G ∧ Positive G) ∧
    ∀ F : MapE (Fin n), Diffeo F →
      (Positive F ↔ Uniform r (Net false σ) F) ∧
      (Positive F ↔ Uniform r (One σ) F) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun _ => network_contact hr hs, fun F df => ?_⟩
  have reg (G : MapE (Fin n)) (g : Net false σ G) : ContDiff ℝ r G :=
    (network_contact hr hs g).1.1
  have full := near_iff_uniform (sm_k df.1 r) reg
  have one := near_iff_uniform (sm_k df.1 r) (C := One σ) (fun G g => reg G g.full)
  have suff (h : Positive F) : Near r (One σ) F := by
    obtain ⟨θ,p⟩ := L42 df (positive_iff.mp h)
    exact (endpoint_gamma r p).trans (fun _ w => gamma_near hr hs hna w)
  have inc (h : Near r (One σ) F) : Near r (Net false σ) F :=
    h.mono (fun _ g => g.full)
  have nec (h : Near r (Net false σ) F) : Positive F :=
    positive_iff.mpr (necessary_near hr hs df h)
  exact ⟨⟨fun h => full.mp (inc (suff h)), fun h => nec (full.mpr h)⟩,
    ⟨fun h => one.mp (suff h), fun h => nec (inc (one.mpr h))⟩⟩

end ContactNN
end

#check ContactNN.paperTheorem
#print axioms ContactNN.paperTheorem
end
