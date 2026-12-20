import Curvature.Analysis.CurveIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Continuous primitives

Lemma 20.4, `st:xb-022:continuous-primitive` (part04.tex, lines 5254–5290).
For a total representative continuous only on the indicated interval,
the integral agrees with the primitive of its clamped restriction.
-/

open Set

namespace Curvature.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c : ℝ} {v : ℝ → E}

theorem continuous_primitive_singleton (v : ℝ → E) (a : ℝ) :
    EqOn (fun t => ∫ r in a..t, v r) (fun _ => 0) (Icc a a) := by
  intro t ht
  simp [le_antisymm ht.2 ht.1]

variable [CompleteSpace E]

theorem continuous_primitive (hab : a < b) (hv : ContinuousOn v (Icc a b))
    (hc : c ∈ Icc a b) :
    ContDiffOn ℝ 1 (fun t => ∫ r in c..t, v r) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => ∫ r in c..s, v r) (v t) (Icc a b) t ∧
      derivWithin (fun s => ∫ r in c..s, v r) (Icc a b) t = v t := by
  let f : C(Icc a b, E) := ⟨_, hv.restrict⟩
  let P := CurveIntegral.primitive hab.le ⟨c, hc⟩ f
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ r in c..t, v r) = CurveIntegral.extend hab.le P t := by
    refine Eq.trans ?_ (CurveIntegral.extend_coe hab.le P ⟨t, ht⟩).symm
    change (∫ r in c..t, v r) = ∫ r in c..t, CurveIntegral.extend hab.le f r
    exact intervalIntegral.integral_congr fun r hr =>
      (CurveIntegral.extend_coe hab.le f ⟨r, uIcc_subset_Icc hc ht hr⟩).symm
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => ∫ r in c..s, v r) (v t) (Icc a b) t :=
    (CurveIntegral.primitive_hasDerivWithinAt hab.le ⟨c, hc⟩ f ⟨t, ht⟩).congr he (he t ht)
  have heq := fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  exact ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨fun t ht => (hd t ht).differentiableWithinAt, hv.congr heq⟩,
    fun t ht => ⟨hd t ht, heq t ht⟩⟩

end Curvature.Parabolic
