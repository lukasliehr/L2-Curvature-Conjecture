import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Finite Hölder products

Lemma 10.10, `st:fm010-1:holder` (part02.tex, lines 7220–7255).
The extended estimates include infinite input seminorms. The real estimates
use finiteness before converting extended nonnegative numbers to reals.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature

variable {X ι 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [NormedField 𝕜]
  {s : Finset ι} {f : ι → X → 𝕜} {q : ι → ℝ≥0∞} {p : ℝ≥0∞}

/-- Extended Hölder inequality on a nonempty finite family. A zero sum of
reciprocals gives exponent infinity, even at an intermediate stage. -/
theorem eLpNorm_finset_prod_le (hs : s.Nonempty)
    (hp : ∑ i ∈ s, (q i)⁻¹ = p⁻¹) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x => ∏ i ∈ s, f i x) p μ ≤ ∏ i ∈ s, eLpNorm (f i) (q i) μ := by
  induction hs using Finset.Nonempty.cons_induction generalizing p with
  | singleton i =>
    have h : q i = p := by simpa using congrArg Inv.inv hp
    simp [h]
  | cons i t hi _ ih =>
    let r := (∑ j ∈ t, (q j)⁻¹)⁻¹
    have hr : ∑ j ∈ t, (q j)⁻¹ = r⁻¹ := by simp [r]
    haveI : ENNReal.HolderTriple (q i) r p := ⟨by rwa [Finset.sum_cons, hr] at hp⟩
    have ht : ∀ j ∈ t, AEStronglyMeasurable (f j) μ :=
      fun j hj => hf j (Finset.mem_cons.mpr (.inr hj))
    have h := eLpNorm_le_mul_of_ae_le_mul (p := q i) (q := r) (r := p)
      (hf i (Finset.mem_cons_self _ _)) (t.aestronglyMeasurable_fun_prod ht) zero_le_one
      (h := fun x => f i x * ∏ j ∈ t, f j x) (.of_forall fun x => by simp [norm_mul])
    simpa only [Finset.prod_cons, ENNReal.ofReal_one, one_mul] using
      h.trans (mul_le_mul_right (ih hr ht) _)

/-- Finite product in Lᵖ with the real norm bound, in particular for real
or complex factors. The reciprocal relation includes all endpoint cases. -/
theorem holder_finset_prod (hs : s.Nonempty)
    (hp : ∑ i ∈ s, (q i)⁻¹ = p⁻¹) (hf : ∀ i ∈ s, MemLp (f i) (q i) μ) :
    MemLp (fun x => ∏ i ∈ s, f i x) p μ ∧
    lpNorm (fun x => ∏ i ∈ s, f i x) p μ ≤ ∏ i ∈ s, lpNorm (f i) (q i) μ := by
  have hm := fun i hi => (hf i hi).aestronglyMeasurable
  have hb := eLpNorm_finset_prod_le hs hp hm
  have hfin := ENNReal.prod_lt_top (s := s) (f := fun i => eLpNorm (f i) (q i) μ)
    (fun i hi => (hf i hi).2)
  have hprod := s.aestronglyMeasurable_fun_prod hm
  refine ⟨⟨hprod, hb.trans_lt hfin⟩, ?_⟩
  rw [← toReal_eLpNorm hprod]
  refine (ENNReal.toReal_mono hfin.ne hb).trans_eq ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i hi => toReal_eLpNorm (hm i hi)

variable {E : Type*} [NormedAddCommGroup E] {u : X → E} {U : Set X} {r : ℝ≥0∞}

/-- Restricted-measure embedding in extended seminorms. The right side
may be infinite. No integrability or bound on the measure is needed here. -/
theorem eLpNorm_restrict_le_of_le (hpr : p ≤ r) (hu : AEStronglyMeasurable u (μ.restrict U)) :
    eLpNorm u p (μ.restrict U) ≤
      μ U ^ (1 / p.toReal - 1 / r.toReal) * eLpNorm u r (μ.restrict U) := by
  simpa only [Measure.restrict_apply_univ, mul_comm] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpr hu

/-- On a set of positive finite measure, a finite right side gives
membership and the corresponding real norm inequality. -/
theorem lpNorm_restrict_le_of_le (hpr : p ≤ r) (hU₀ : 0 < μ U) (hU : μ U < ∞)
    (hu : MemLp u r (μ.restrict U)) :
    MemLp u p (μ.restrict U) ∧ lpNorm u p (μ.restrict U) ≤
      (μ U).toReal ^ (1 / p.toReal - 1 / r.toReal) * lpNorm u r (μ.restrict U) := by
  have hb := eLpNorm_restrict_le_of_le hpr hu.1
  have hfin := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg' (y := 1 / p.toReal - 1 / r.toReal) hU₀ hU.ne)
    hu.eLpNorm_ne_top
  refine ⟨⟨hu.1, hb.trans_lt (lt_top_iff_ne_top.mpr hfin)⟩, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, toReal_eLpNorm hu.1] using
    ENNReal.toReal_mono hfin hb

end Curvature
