import Curvature.Coulomb.Window.Coefficients
import Curvature.Coulomb.Window.LeafFunctions

/-!
# Continuity of the intrinsic norms in the leaf

For Lemma `st:fd043-1:window-spaces`. The `L²` norm of a field on a leaf is an integral over
`ℝ³` whose integrand is a polynomial in the inverse metric matrix, the density and the Cartesian
components. If these depend continuously on a parameter and the components are dominated by one
square integrable function, the norm is a continuous function of the parameter.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open CoordinateDensity (matrix density)
open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Window (EquivalentNorm)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared length in the identity chart. -/
theorem length_sq_refl {g : BilinearField I X} (hg : IsRiemannian I g) {i : ℕ}
    (U : Field X V i) (x : X) : length hg U x ^ 2 =
      ∑ a : Fin i → Fin 3, ∑ d : Fin i → Fin 3, (∏ k, (matrix g x)⁻¹ (a k) (d k)) *
        ⟪slotArray U x a, slotArray U x d⟫ := by
  have h := pair_entries hg refl_chart U U (mem_univ x : x ∈ (ξ).target)
  rw [gram_refl] at h
  have hl : length hg U x ^ 2 = pair hg U U x := by
    rw [pair, Sequence.Bundle.pair_self]
  rw [hl]
  refine Eq.trans h ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [entry_refl, entry_refl]
  rfl

namespace CoordinateLeaf

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The `L²` norm as an integral in the global coordinates. -/
theorem size_eq_sqrt (S : CoordinateLeaf) {i : ℕ} {U : Field X V i} (hU : Mem S.riem 2 U) :
    size S.riem 2 U = √(∫ x, density S.g x * length S.riem U x ^ 2) := by
  have hf := hU.memLp
  have hs : size S.riem 2 U ^ 2 = ∫ x, length S.riem U x ^ 2 ∂volumeMeasure S.riem := by
    rw [size, ← Lp.norm_toLp _ hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact (sq (length S.riem U x)).symm
  rw [integral_density] at hs
  simp only [smul_eq_mul] at hs
  rw [← hs, Real.sqrt_sq (show 0 ≤ size S.riem 2 U from ENNReal.toReal_nonneg)]

/-- The norm of a dominated continuous family of fields on a continuous family of leaves. -/
theorem size_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {i : ℕ}
    (S : T → CoordinateLeaf) {Λ : ℝ} (hΛ : ∀ t, (S t).ratio = Λ)
    (hS : ∀ x, Continuous fun t => matrix (S t).g x) {U : T → Field X V i}
    (hU : ∀ t, Mem (S t).riem 2 (U t)) {h : X → ℝ} (hh : MemLp h 2 volume)
    (hb : ∀ t, ∀ᵐ x, ‖slotArray (U t) x‖ ≤ h x)
    (hc : ∀ x J, Continuous fun t => slotArray (U t) x J) :
    Continuous fun t => size (S t).riem 2 (U t) := by
  have he : (fun t => size (S t).riem 2 (U t)) = fun t =>
      √(∫ x, density (S t).g x * length (S t).riem (U t) x ^ 2) :=
    funext fun t => (S t).size_eq_sqrt (hU t)
  rw [he]
  refine Real.continuous_sqrt.comp (continuous_of_dominated
    (bound := fun x => Λ ^ (3/2:ℝ) * ((√Λ ^ i) ^ 2 * h x ^ 2)) (fun t => ?_) (fun t => ?_)
      ((hh.integrable_sq.const_mul _).const_mul _) (.of_forall fun x => ?_))
  · have hd : AEStronglyMeasurable (density (S t).g) (volume : Measure X) :=
      (CoordinateDensity.density_smooth (S t).riem).continuous.aestronglyMeasurable
    have hl : AEStronglyMeasurable (length (S t).riem (U t)) (volume : Measure X) :=
      (hU t).memLp.1.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs => by
        have := (ae_density (S t).riem (P := fun x => x ∉ s)).mp
          (measure_eq_zero_iff_ae_notMem.mp hs)
        exact measure_eq_zero_iff_ae_notMem.mpr this)
    exact hd.mul (hl.pow 2)
  · filter_upwards [hb t] with x hx
    have hr := (S t).one_le
    have hm := (S t).comparable
    have hd := (coefficient_bounds (S t).riem hr hm x).2.1
    have hl := (length_comparison (S t).riem hr hm (U t) x).1
    rw [hΛ t] at hd hl
    have hp := density_positive (S t).riem x
    have hn := length_nonneg (S t).riem (U t) x
    have hz : 0 ≤ √Λ ^ i := pow_nonneg (Real.sqrt_nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _)), ← mul_pow]
    exact mul_le_mul hd.2 (pow_le_pow_left₀ hn (hl.trans (mul_le_mul_of_nonneg_left hx hz)) 2)
      (sq_nonneg _) (hp.le.trans hd.2)
  · have hm := hS x
    have hdet (t : T) : (matrix (S t).g x).det ≠ 0 :=
      (Real.sqrt_pos.mp (density_positive (S t).riem x)).ne'
    have hi : Continuous fun t => (matrix (S t).g x)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hm.matrix_det.inv₀ hdet).smul hm.matrix_adjugate
    have hl : (fun t => length (S t).riem (U t) x ^ 2) = fun t =>
        ∑ a : Fin i → Fin 3, ∑ d : Fin i → Fin 3, (∏ k, (matrix (S t).g x)⁻¹ (a k) (d k)) *
          ⟪slotArray (U t) x a, slotArray (U t) x d⟫ :=
      funext fun t => length_sq_refl (S t).riem (U t) x
    refine Continuous.mul (Real.continuous_sqrt.comp hm.matrix_det) ?_
    rw [hl]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun d _ =>
      (continuous_finsetProd _ fun k _ => hi.matrix_elem _ _).mul ((hc x a).inner (hc x d))

/-- The norm of `H¹_ext` of a fixed coordinate class on a continuous family of leaves. -/
theorem normH_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (S : T → CoordinateLeaf) {Λ B : ℝ} (hΛ : ∀ t, (S t).ratio = Λ) (hB : ∀ t, (S t).bound = B)
    (hS : ∀ x, Continuous fun t => matrix (S t).g x)
    (hs : ∀ c i j x, Continuous fun t => symbol (S t).g c i j x) (F : H1 ℝ (Form V)) :
    Continuous fun t => ((S t).normH V).size F := by
  have h₂ (t : T) : ∀ᵐ x, fieldTwo (fun x => F.gradient x - (S t).connection V x (F.value x)) x =
      fieldTwo ((S t).covL V F) x := (S t).covL_fields F .rfl .rfl
  have he : (fun t => ((S t).normH V).size F) = fun t => size (S t).riem 2 (fieldOne F.value) +
      size (S t).riem 2 (fieldTwo fun x => F.gradient x - (S t).connection V x (F.value x)) :=
    funext fun t => ((S t).normH_size F).trans
      (congrArg (size (S t).riem 2 (fieldOne F.value) + ·) ((S t).size_congr 2 (h₂ t)).symm)
  rw [he]
  refine Continuous.add ?_ ?_
  · refine size_continuous S hΛ hS (fun t => (S t).one_mem F.value) (Lp.memLp F.value).norm
      (fun t => .of_forall fun x => ?_) fun x J => ?_
    · rw [slotArray_one, Function.comp_apply, (slotsOne V).norm_map]
    · exact continuous_const
  · refine size_continuous S hΛ hS (fun t => ((S t).two_mem ((S t).covL V F)).congr
      ((ae_density (S t).riem).mpr ((h₂ t).mono fun _ hx => hx.symm)))
      ((Lp.memLp F.gradient).norm.add ((Lp.memLp F.value).norm.const_mul (27 * B)))
      (fun t => .of_forall fun x => ?_) fun x J => ?_
    · rw [slotArray_two, Function.comp_apply, (slotsTwo V).norm_map]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [← hB t]
      exact ((S t).connection V x).le_of_opNorm_le ((S t).connection_norm_le x) _
    · have hj : (fun t => slotArray (fieldTwo fun x => F.gradient x -
          (S t).connection V x (F.value x)) x J) = fun t => F.gradient x (J 0) (J 1) -
            ∑ c, symbol (S t).g c (J 0) (J 1) x • F.value x c := by
        funext t
        rw [slotArray_two]
        change F.gradient x (J 0) (J 1) - (S t).connection V x (F.value x) (J 0) (J 1) = _
        rw [connection_apply]
      rw [hj]
      exact continuous_const.sub (continuous_finsetSum _ fun c _ =>
        (hs c _ _ x).smul continuous_const)

end CoordinateLeaf
end Curvature.Coulomb
