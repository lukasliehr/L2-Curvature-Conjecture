import Curvature.Optical.Volterra.Weight
import Curvature.Sobolev.Operators
import Curvature.Analysis.Leibniz

/-!
# Invert the Volterra equation on a compact interval

Lemma 29.12 (`st:fd031-1:volterra`). Exponential conjugation puts
the integral operator within the radius of the Neumann series.
The resulting equivalence also supplies the linearization in Lemma 29.13.
-/

open Filter MeasureTheory Set Real
open scoped ContDiff Topology Ring
open Curvature.Parabolic Curvature.CurveIntegral

noncomputable section

namespace Curvature.Optical

variable {a b : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem volterra_isUnit (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) :
    IsUnit (1 - volterraOperator q A) := by
  let β := 1 + 2 * ‖A‖
  have hp : 0 < β := by unfold β; positivity
  let L := pathWeight Y q (-β)
  let R := pathWeight Y q β
  let M := volterraOperator q A
  have hl : L * R = 1 := pathWeight_inv q β
  have hr : R * L = 1 := by simpa only [neg_neg] using pathWeight_inv (Y := Y) q (-β)
  have hu : IsUnit L := ⟨⟨L, R, hl, hr⟩, rfl⟩
  have hv : IsUnit R := ⟨⟨R, L, hr, hl⟩, rfl⟩
  have hnorm : ‖-(L * M * R)‖ < 1 := by
    refine lt_of_eq_of_lt (norm_neg (L * M * R)) ?_
    refine (volterra_conjugate_bound q A hp).trans_lt ((div_lt_iff₀ hp).mpr ?_)
    unfold β
    linarith [norm_nonneg A]
  obtain ⟨_, _, hi, hj, _⟩ := Sobolev.neumann _ hnorm
  have hc : IsUnit (L * (1 - M) * R) := by
    rw [mul_sub, mul_one, sub_mul, hl, sub_eq_add_neg]
    exact ⟨⟨_, _, hi, hj⟩, rfl⟩
  have h := (hv.mul hc).mul hu
  rw [← mul_assoc, ← mul_assoc, hr, one_mul, mul_assoc, hr, mul_one] at h
  exact h

/-- The asserted continuous linear equivalence for `I - M`. -/
def volterraEquiv (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) :
    Path a b Y ≃L[ℝ] Path a b Y :=
  ContinuousLinearEquiv.ofUnit (volterra_isUnit q A).unit

theorem volterraEquiv_eq (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) :
    (volterraEquiv q A).toContinuousLinearMap = 1 - volterraOperator q A := rfl

theorem volterraEquiv_apply (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) (h : Path a b Y) :
    volterraEquiv q A h = h - volterraOperator q A h := rfl

/-- Integrating and differentiating the linear equation are inverse operations,
also before the initial time. -/
theorem volterra_iff (hab : a ≤ b) (q : Icc a b) (A : Path a b (Y →L[ℝ] Y))
    (f u : Path a b Y) (y : Y) :
    volterraEquiv q A u = ContinuousMap.const (Icc a b) y + primitive hab q f ↔
      u q = y ∧ ∀ t : Icc a b,
        HasDerivWithinAt (extend hab u) (A t (u t) + f t) (Icc a b) t := by
  let g := pathOperator A u + f
  have he : primitive hab q g = volterraOperator q A u + primitive hab q f :=
    map_add (primitive hab q) (pathOperator A u) f
  rw [volterraEquiv_apply, sub_eq_iff_eq_add, add_assoc, add_comm (primitive hab q f), ← he]
  constructor
  · intro hu
    constructor
    · rw [hu, ContinuousMap.add_apply, ContinuousMap.const_apply, primitive_apply,
        CurveIntegral.integral_same, add_zero]
    · intro t
      have hd := (primitive_hasDerivWithinAt hab q g t).const_add y
      have hfun : extend hab u = fun s => y + extend hab (primitive hab q g) s := by
        rw [hu]
        rfl
      rw [hfun]
      exact hd
  · rintro ⟨hu, hd⟩
    apply ContinuousMap.ext
    intro t
    have hg : u t - u q = CurveIntegral.integral hab g q t :=
      sub_eq_integral hab (w := u) (f := g) hd q t
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, primitive_apply, ← hg, hu]
    abel

omit [CompleteSpace Y] in
theorem volterra_regular (hab : a < b) {A : Path a b (Y →L[ℝ] Y)} {f u : Path a b Y}
    (hd : ∀ t : Icc a b, HasDerivWithinAt (extend hab.le u) (A t (u t) + f t) (Icc a b) t) :
    ContDiffOn ℝ 1 (extend hab.le u) (Icc a b) ∧
    (ContDiffOn ℝ ∞ (extend hab.le A) (Icc a b) →
      ContDiffOn ℝ ∞ (extend hab.le f) (Icc a b) →
      ContDiffOn ℝ ∞ (extend hab.le u) (Icc a b)) := by
  have hu := uniqueDiffOn_Icc hab
  have h : ∀ t ∈ Icc a b, HasDerivWithinAt (extend hab.le u)
      (extend hab.le A t (extend hab.le u t) + extend hab.le f t) (Icc a b) t := by
    intro t ht
    let s : Icc a b := ⟨t, ht⟩
    exact (show HasDerivWithinAt (extend hab.le u)
      (extend hab.le A s (extend hab.le u s) + extend hab.le f s) (Icc a b) s by
        simp only [extend_coe]; exact hd s)
  have hdiff : DifferentiableOn ℝ (extend hab.le u) (Icc a b) :=
    fun t ht => (h t ht).differentiableWithinAt
  have heq : EqOn (derivWithin (extend hab.le u) (Icc a b))
      (fun t => extend hab.le A t (extend hab.le u t) + extend hab.le f t) (Icc a b) :=
    fun t ht => (h t ht).derivWithin (hu t ht)
  constructor
  · refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨hdiff, ?_⟩
    exact (((continuous_extend hab.le A).clm_apply (continuous_extend hab.le u)).add
      (continuous_extend hab.le f)).continuousOn.congr heq
  · intro hA hf
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr (continuous_extend hab.le u).continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hdiff, by simp,
        (((contDiffOn_infty.mp hA n).clm_apply ih).add (contDiffOn_infty.mp hf n)).congr heq⟩

/-- **Lemma 29.12**. Existence and uniqueness in the continuous path
space, with the full within-interval derivative and smoothness consequence. -/
theorem volterra_solution (hab : a < b) (q : Icc a b) (A : Path a b (Y →L[ℝ] Y))
    (f : Path a b Y) (y : Y) :
    ∃! u : Path a b Y, u q = y ∧
      (∀ t : Icc a b, HasDerivWithinAt (extend hab.le u) (A t (u t) + f t) (Icc a b) t) ∧
      ContDiffOn ℝ 1 (extend hab.le u) (Icc a b) := by
  let g := ContinuousMap.const (Icc a b) y + primitive hab.le q f
  let u := (volterraEquiv q A).symm g
  have h : volterraEquiv q A u = g := (volterraEquiv q A).apply_symm_apply g
  obtain ⟨hu, hd⟩ := (volterra_iff hab.le q A f u y).mp h
  refine ⟨u, ⟨hu, hd, (volterra_regular hab hd).1⟩, ?_⟩
  intro w hw
  exact (volterraEquiv q A).injective (((volterra_iff hab.le q A f w y).mpr
    ⟨hw.1, hw.2.1⟩).trans h.symm)

end Curvature.Optical
