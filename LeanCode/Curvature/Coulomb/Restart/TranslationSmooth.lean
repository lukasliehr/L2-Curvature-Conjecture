import Curvature.Coulomb.Restart.Translation
import Curvature.Coulomb.Window.Evaluation

/-!
# Smooth dependence on the translation

For Lemma `st:fd043-1:window-implicit`. The translation loses one derivative in `Hʳ` and two in
`C_b^r` for each derivative in the translation parameter. Hence `(t,z) ↦ τ_z f_t` is smooth on
`[a,b] × ℝ³` with values in `C_b¹`, respectively `H¹`, when `f` is a smooth path in all `C_b^r`,
respectively in all `Hʳ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Shift

open Harmonic (X)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (HasWeakDeriv axis)
open Connection (Buffer.Path)
open Connection.Buffer (Cb H Tuple join shift advance zero)
open Weighted (JetIndex degree)
open Mixed (unitIndex)
open Window (graphEquiv graphEquiv_value testH testH_ae testH_dense slotL sum_slotL evaluationD
  evaluationD_apply evaluation_contDiff BoundedPath SobolevPath firstIndex first_directions)

section Slope

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

/-- The linear map `v ↦ Σ vᵢ gᵢ`. -/
def slope (g : Fin 3 → E) : X →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight (g i)

theorem slope_apply (g : Fin 3 → E) (v : X) : slope g v = ∑ i, v i • g i := by
  simp only [slope, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem comp_slope (T : E →L[ℝ] F) (g : Fin 3 → E) : T.comp (slope g) = slope fun i => T (g i) :=
  ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.comp_apply, slope_apply, slope_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _

theorem slope_norm (g : Fin 3 → E) : ‖slope g‖ ≤ ∑ i, ‖g i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [slope_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

theorem slope_sub (g h : Fin 3 → E) : slope g - slope h = slope fun i => g i - h i :=
  ContinuousLinearMap.ext fun v => by
    rw [_root_.sub_apply, slope_apply, slope_apply, slope_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm

theorem slope_axis (T : X →L[ℝ] E) : T = slope fun i => T (axis i) :=
  ContinuousLinearMap.ext fun v => by
    have hv : ∑ i, v i • (axis i : X) = v := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
      exact h
    rw [slope_apply]
    conv_lhs => rw [← hv, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _

theorem slope_uniform {g : Fin 3 → X → E} (h : ∀ i, UniformContinuous (g i)) :
    UniformContinuous fun x => slope fun i => g i x := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have hi (i : Fin 3) := Metric.uniformContinuous_iff.mp (h i) (ε / 4) (by positivity)
  choose δ hδ hb using hi
  refine ⟨min (δ 0) (min (δ 1) (δ 2)), lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)), fun {x y} hx => ?_⟩
  have h₀ := hb 0 (hx.trans_le (min_le_left _ _))
  have h₁ := hb 1 (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h₂ := hb 2 (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm] at h₀ h₁ h₂ ⊢
  rw [slope_sub]
  refine (slope_norm _).trans_lt ?_
  rw [Fin.sum_univ_three]
  linarith

theorem evaluationD_flip {S : ℕ → Type*} [∀ r, NormedAddCommGroup (S r)]
    [∀ r, NormedSpace ℝ (S r)] (δ : ∀ r, X → S r →L[ℝ] E) (d : ∀ r, Fin 3 → S (r+1) →L[ℝ] S r)
    (r : ℕ) (x : X) (u : S (r+1)) :
    (evaluationD δ d r x).flip u = slope fun i => δ r x (d r i u) :=
  ContinuousLinearMap.ext fun v => (evaluationD_apply r x v u).trans (slope_apply _ v).symm

/-- A uniformly continuous derivative gives a uniform first order expansion. -/
theorem taylor_uniform {f : X → E} {D : X → X →L[ℝ] E} (hf : ∀ x, HasFDerivAt f (D x) x)
    (hD : UniformContinuous D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, ‖h‖ < δ → ∀ x, ‖f (x + h) - f x - D x h‖ ≤ ε * ‖h‖ := by
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hD ε hε
  refine ⟨δ, hδ, fun h hh x => ?_⟩
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := D) (φ := D x)
    (C := ε) (s := Metric.ball x δ) (x := x) (y := x + h)
    (fun y _ => (hf y).hasFDerivWithinAt) (fun y hy => ?_) (convex_ball x δ)
    (Metric.mem_ball_self hδ) (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
  · rwa [add_sub_cancel_left] at hm
  · rw [← dist_eq_norm]
    exact (hb hy).le

/-- The derivative of an action by translations is determined at the origin. -/
theorem derivative_shifted (σ : X → E →L[ℝ] E) (hσ : ∀ y z f, σ y (σ z f) = σ (y + z) f)
    {f : E} {g : Fin 3 → E} (h : HasFDerivAt (fun z => σ z f) (slope g) 0) (z : X) :
    HasFDerivAt (fun z => σ z f) (slope fun i => σ z (g i)) z := by
  have h₁ : HasFDerivAt (fun y : X => y - z) (ContinuousLinearMap.id ℝ X) z :=
    (hasFDerivAt_id z).sub_const z
  have h₂ : HasFDerivAt (fun z => σ z f) (slope g) (z - z) := by rwa [sub_self]
  have h₃ := (σ z).hasFDerivAt.comp z (HasFDerivAt.comp (g := fun z => σ z f)
    (f := fun y : X => y - z) z h₂ h₁)
  rw [ContinuousLinearMap.comp_id, comp_slope] at h₃
  refine h₃.congr_of_eventuallyEq (.of_forall fun y => ?_)
  change σ y f = σ z (σ (y - z) f)
  rw [hσ, add_sub_cancel]

/-- Differentiability can be tested after an isometric inclusion. -/
theorem lift_hasFDerivAt (ι : E →ₗᵢ[ℝ] F) {f : X → E} {f' : X →L[ℝ] E} {x : X}
    (h : HasFDerivAt (fun y => ι (f y)) (ι.toContinuousLinearMap.comp f') x) :
    HasFDerivAt f f' x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  filter_upwards [Asymptotics.isLittleO_iff.mp h.isLittleO hc] with y hy
  refine Eq.trans_le ?_ hy
  rw [← ι.norm_map, map_sub, map_sub]
  rfl

/-- Differentiability in a space of tuples can be tested on the components. -/
theorem tuple_slope {r : ℕ} (M : Submodule ℝ (Tuple r E)) {f : X → M} {g : Fin 3 → M} {x : X}
    (h : ∀ α, HasFDerivAt (fun y => (f y).val α) (slope fun i => (g i).val α) x) :
    HasFDerivAt f (slope g) x := by
  refine lift_hasFDerivAt M.subtypeₗᵢ ?_
  rw [comp_slope, ← hasFDerivWithinAt_univ]
  refine (hasFDerivWithinAt_piLp 1).mpr fun α => ?_
  rw [hasFDerivWithinAt_univ, comp_slope]
  exact h α

end Slope

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The translation of bounded continuous functions. -/
def shiftB (z : X) : (X →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E) where
  toFun f := f.compContinuous ⟨fun x => x + z, by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm (f.norm_compContinuous_le _) ?_
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    have h := (f.compContinuous ⟨fun x : X => x + z, by fun_prop⟩).norm_coe_le_norm (x - z)
    change ‖f (x - z + z)‖ ≤ _ at h
    rwa [sub_add_cancel] at h

theorem shiftB_apply (z : X) (f : X →ᵇ E) (x : X) : shiftB z f x = f (x + z) := rfl

theorem shiftB_shiftB (y z : X) (f : X →ᵇ E) : shiftB y (shiftB z f) = shiftB (y + z) f :=
  BoundedContinuousFunction.ext fun x => congrArg f (add_assoc x y z)

theorem shiftB_hasFDerivAt {f : X →ᵇ E} {g : Fin 3 → X →ᵇ E}
    (hf : ∀ x, HasFDerivAt f (slope fun i => g i x) x) (hg : ∀ i, UniformContinuous (g i)) (z : X) :
    HasFDerivAt (fun z => shiftB z f) (slope fun i => shiftB z (g i)) z := by
  refine derivative_shifted (E := X →ᵇ E) (fun z => (shiftB z).toContinuousLinearMap)
    shiftB_shiftB ?_ z
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  obtain ⟨δ, hδ, hb⟩ := taylor_uniform hf (slope_uniform hg) hc
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
  rw [sub_zero]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  refine Eq.trans_le ?_ (hb h (mem_ball_zero_iff.mp hh) x)
  change ‖f (x + h) - f (x + 0) - slope g h x‖ = _
  rw [add_zero, slope_apply, slope_apply]
  refine congrArg (fun w => ‖f (x + h) - f x - w‖) ?_
  rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  rfl

/-- The translation on `C_b^r`. -/
def shiftC (r : ℕ) (z : X) : Cb r E →L[ℝ] Cb r E :=
  (join (r := r) fun α => (shiftB z : (X →ᵇ E) →ₗᵢ[ℝ] (X →ᵇ E)).toContinuousLinearMap.comp
    (Cb.read α)).codRestrict _ fun u α ha i x t => by
      have h := u.property α ha i (x + z) t
      have he (s : ℝ) : x + z + s • (axis i : X) = x + s • axis i + z := add_right_comm _ _ _
      simp only [he] at h
      exact h

theorem read_shiftC {r : ℕ} (z : X) (u : Cb r E) (α : JetIndex r) :
    Cb.read α (shiftC r z u) = shiftB z (Cb.read α u) := rfl

theorem field_shiftC {r : ℕ} (z : X) (u : Cb r E) :
    Cb.field (shiftC r z u) = fun x => Cb.field u (x + z) := rfl

/-- A component of order less than `r` of an element of `C_b^r` is uniformly continuous. -/
theorem uniform_read {r : ℕ} (u : Cb r E) (α : JetIndex r) (ha : degree α.val < r) :
    UniformContinuous (u.val α) := by
  obtain ⟨hd, he⟩ := Cb.differential u α ha
  let C : NNReal := ⟨∑ i, ‖u.val (advance α ha i)‖, by positivity⟩
  refine (lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (C := C) hd fun x => ?_).uniformContinuous
  rw [he]
  refine NNReal.coe_le_coe.mp ((slope_norm fun i => u.val (advance α ha i) x).trans ?_)
  exact Finset.sum_le_sum fun i _ => (u.val (advance α ha i)).norm_coe_le_norm x

theorem read_congr {r : ℕ} (u : Cb r E) {α β : JetIndex r} (h : α.val = β.val) :
    Cb.read α u = Cb.read β u := by rw [Subtype.ext h]

theorem degree_zero_add (r : ℕ) : degree (0 : Weighted.Index) + 1 ≤ 1 + r := by
  simp [degree]

theorem degree_unit_add (i : Fin 3) {r s : ℕ} (h : 1 + r ≤ s) : degree (unitIndex i) + r ≤ s := by
  rwa [Weighted.degree_unit]

/-- The translation from `C_b^{1+2r}` to `C_b¹`. -/
def orbitC (r : ℕ) (z : X) : Cb (1 + 2 * r) E →L[ℝ] Cb 1 E :=
  (shiftC 1 z).comp (Cb.derivative (β := 0) (degree_zero_add (2 * r)))

theorem field_orbitC (r : ℕ) (z : X) (u : Cb (1 + 2 * r) E) :
    Cb.field (orbitC r z u) = fun x => Cb.field u (x + z) := by
  refine (field_shiftC z _).trans (funext fun x => congrFun ?_ (x + z))
  exact (Cb.derivative_field _ u).trans (Mixed.derivs_zero axis _)

theorem orbitC_norm (r : ℕ) (z : X) : ‖(orbitC r z : Cb (1 + 2 * r) E →L[ℝ] Cb 1 E)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, Cb.norm_eq, Cb.norm_eq]
  have h (α : JetIndex 1) : ‖Cb.read α (orbitC r z u)‖ =
      ‖Cb.read (shift (degree_zero_add (2 * r)) α) u‖ := (shiftB z).norm_map _
  refine (Finset.sum_congr rfl fun α _ => h α).trans_le ?_
  refine (Finset.sum_map Finset.univ (shift (degree_zero_add (2 * r)))
    fun β => ‖Cb.read β u‖).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

/-- The partial derivatives in the scale `C_b^{1+2r}`. -/
def stepC (r : ℕ) (i : Fin 3) : Cb (1 + 2 * (r + 1)) E →L[ℝ] Cb (1 + 2 * r) E :=
  Cb.derivative (β := unitIndex i) (degree_unit_add i (by omega))

theorem orbitC_hasFDerivAt (r : ℕ) (z : X) (u : Cb (1 + 2 * (r + 1)) E) :
    HasFDerivAt (fun y => orbitC (r + 1) y u)
      ((evaluationD (F := fun r => Cb (1 + 2 * r) E) orbitC stepC r z).flip u) z := by
  refine HasFDerivAt.congr_fderiv ?_
    (evaluationD_flip (S := fun r => Cb (1 + 2 * r) E) orbitC stepC r z u).symm
  refine tuple_slope (E := X →ᵇ E) (Cb 1 E) fun α => ?_
  have hα : degree α.val ≤ 1 := Weighted.mem_indices.mp α.property
  let β := shift (degree_zero_add (2 * (r + 1))) α
  have hβ : β.val = α.val := zero_add _
  have hd : degree β.val < 1 + 2 * (r + 1) := by rw [hβ]; omega
  obtain ⟨h₁, h₂⟩ := Cb.differential u β hd
  have h₃ (x : X) : HasFDerivAt (u.val β) (slope fun i => u.val (advance β hd i) x) x := by
    have h := (h₁ x).hasFDerivAt
    rw [h₂] at h
    exact h
  have h₄ (i : Fin 3) : UniformContinuous (u.val (advance β hd i)) := by
    refine uniform_read u _ ?_
    change degree (β.val + unitIndex i) < _
    rw [Weighted.degree_step, hβ]
    omega
  have h₅ := shiftB_hasFDerivAt h₃ h₄ z
  have h₆ (i : Fin 3) : shiftB z (u.val (advance β hd i)) =
      Cb.read α (orbitC r z (stepC r i u)) :=
    congrArg (shiftB z) (read_congr u (add_comm _ _))
  rw [show (fun i => shiftB z (u.val (advance β hd i))) = _ from funext h₆] at h₅
  exact h₅

/-- The translation on `C_b^{1+2(r+1)}` with values in `C_b¹` is of class `Cʳ`. -/
theorem orbitC_smooth (r : ℕ) : ContDiff ℝ r fun z =>
    (orbitC (r + 1) z : Cb (1 + 2 * (r + 1)) E →L[ℝ] Cb 1 E) :=
  evaluation_contDiff (F := fun r => Cb (1 + 2 * r) E) orbitC_norm orbitC_hasFDerivAt r

end Bounded
end Curvature.Coulomb.Shift
