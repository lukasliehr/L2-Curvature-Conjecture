import Curvature.Heat.TimeProduct.Rule

/-!
# Bochner primitives and the quadratic time rule

Lemma 22.13 (`st:heat-a:time-product`). The underlying scalars
are real, even when the target Banach space is complex. The rule
also applies to a given primitive without a weak equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions ComplexConjugate
noncomputable section

namespace Curvature.Heat
open Fourier.TimeSlices (length triangle interval_eq interval_integrable WeakTime Represents representative)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b s t : ℝ} {U g : ℝ → X}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

local notation "B" => X →L[ℝ] X →L[ℝ] ℂ

theorem quadratic_time (L : B) (hL : ∀ x y, L y x = conj (L x y))
    (hg : Integrable g (length a b)) (hU : ContinuousOn U (Icc a b))
    (hp : ∀ t ∈ Icc a b, U t = U a + ∫ r in a..t, g r) (ht : t ∈ Icc a b) :
    L (U t) (U t) - L (U a) (U a) =
      ((2 * (∫ r in a..t, L (g r) (U r)).re : ℝ) : ℂ) := by
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hh : Integrable g (length a t) :=
    hg.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2))
  rw [time_product L ht.1 hh (hU.mono hi) (fun _ hx => hp _ (hi hx))]
  have he : (fun r => L (U r) (g r)) = fun r => conj (L (g r) (U r)) :=
    funext fun _ => hL _ _
  rw [he,intervalIntegral.intervalIntegral_conj,Complex.add_conj]

theorem quadratic_ac (L : B) (hL : ∀ x y, L y x = conj (L x y))
    (hab : a ≤ b) (hg : Integrable g (length a b)) (hU : ContinuousOn U (Icc a b))
    (hp : ∀ t ∈ Icc a b, U t = U a + ∫ r in a..t, g r) :
    AbsolutelyContinuousOnInterval (fun r => L (U r) (U r)) a b := by
  let f (r : ℝ) := L (g r) (U r)
  have hi := time_test_integrable L hg hU
  have hh := interval_integrable (Complex.reCLM.integrable_comp hi)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  let F (t : ℝ) := 2 * ∫ r in a..t, (f r).re
  have ha : AbsolutelyContinuousOnInterval F a b :=
    (hh.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2
  have he (t : ℝ) (ht : t ∈ uIcc a b) :
      L (U t) (U t) = (F t : ℂ) + L (U a) (U a) := by
    rw [uIcc_of_le hab] at ht
    have hu := interval_integrable hi (left_mem_Icc.mpr hab) ht
    have hr : (∫ r in a..t, (f r).re) = (∫ r in a..t, f r).re :=
      Complex.reCLM.intervalIntegral_comp_comm hu
    apply sub_eq_iff_eq_add.mp
    rw [quadratic_time L hL hg hU hp ht]
    unfold F
    rw [hr]
  rw [absolutelyContinuousOnInterval_iff] at ha ⊢
  intro ε hε
  obtain ⟨δ,hd,hδ⟩ := ha ε hε
  refine ⟨δ,hd,fun P hP hs => ?_⟩
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi' => ?_) (hδ P hP hs)
  rw [he _ (hP.1 i hi').1,he _ (hP.1 i hi').2,dist_add_right,Complex.isometry_ofReal.dist_eq]

theorem quadratic_representative (L : B) (hL : ∀ x y, L y x = conj (L x y))
    {u : ℝ → X} (hab : a < b) (hu : Integrable u (length a b)) (hg : Integrable g (length a b))
    (hw : WeakTime a b u g) :
    ∃ U, Represents a b u g U ∧
      (∀ W, ContinuousOn W (Icc a b) → W =ᵐ[length a b] u → EqOn U W (Icc a b)) ∧
      (∀ t ∈ Icc a b, U t = U a + ∫ r in a..t, g r) ∧
      (∀ t ∈ Icc a b, L (U t) (U t) - L (U a) (U a) =
        ((2 * (∫ r in a..t, L (g r) (U r)).re : ℝ) : ℂ)) ∧
      AbsolutelyContinuousOnInterval (fun r => L (U r) (U r)) a b := by
  obtain ⟨Z,hZ⟩ := representative hab hu hg hw
  have hp := fun t (ht : t ∈ Icc a b) => hZ.formula ht
  exact ⟨Z,hZ,fun _ => hZ.unique hab,hp,
    fun _ => quadratic_time L hL hg hZ.continuous hp,quadratic_ac L hL hab.le hg hZ.continuous hp⟩

end Curvature.Heat
