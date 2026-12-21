import Curvature.Regional.Atoms.Multiplier
import Curvature.Regional.Norms.Basic
import Curvature.Registration.SignedReference

/-!
# Unweighted full-face flux of a registered member

Lemma 125.16 (`st:fd188-2:member`), step 2. Integrate the induced section
areas against Lebesgue time. The signed lapse bound gives a comparison of
measures on each sheet before the closed cut is imposed. Taking squares
and suprema in extended order covers zero and infinite fluxes alike.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Angular (Sphere)
open Regional (Field faceLength faceNorm flux two_square)

attribute [local instance] UnitPhase.leafCountable

variable {terminal : Bool} {R : UnitSlab terminal} {m n : ℕ}
    (P : UnitPhase R) (θ : Sphere) (v : ℝ)

/-- The time integral of induced section area, with no lapse factor. -/
def unweightedMeasure : Measure (P.face θ v) := (P.setting θ).nuT v

theorem unweighted_integral {f : R.M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.val ∂unweightedMeasure P θ v) =
      ∫⁻ r in R.J.carrier, ∫⁻ p, f p ∂(P.setting θ).sectionMeasure r v :=
  (P.setting θ).nuT_ambient v hf

theorem unweighted_sheet {f : P.face θ v → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂unweightedMeasure P θ v) =
      ∫⁻ r in R.J.carrier, ∫⁻ p, f p ∂(P.setting θ).sheetSection v r :=
  (P.setting θ).lintegral_nuT v hf

theorem unweighted_time (s : ℝ) :
    unweightedMeasure P θ v {p | R.τ p.val = s} = 0 :=
  (P.setting θ).nuT_section v s

theorem weighted_measure :
    P.μL θ v = (unweightedMeasure P θ v).withDensity
      (fun p => ENNReal.ofReal (R.n p.val)) := rfl

theorem unweighted_le (h : ∀ p, 1/2 ≤ R.n p) :
    (1/2 : ℝ≥0∞) • unweightedMeasure P θ v ≤ P.μL θ v := by
  rw [weighted_measure,← withDensity_const]
  apply withDensity_mono
  refine .of_forall fun p => ?_
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (h p.val)

def unweightedNorm (W : Field R (m+1)) (D : Set R.M) :=
  eLpNorm (fun q : P.face θ v => faceLength P W θ q.val) 2
    ((unweightedMeasure P θ v).restrict (Subtype.val ⁻¹' D))

def unweightedFlux (ph : Fin n → UnitPhase R) (W : Field R (m+1)) (D : Set R.M) :=
  ⨆ i, ⨆ w, ⨆ r, unweightedNorm (ph i) w r W D

theorem unweighted_square (W : Field R (m+1)) (D : Set R.M) :
    unweightedNorm P θ v W D ^ 2 =
      ∫⁻ p in Subtype.val ⁻¹' D, ENNReal.ofReal (faceLength P W θ p.val ^ 2)
        ∂unweightedMeasure P θ v := by
  rw [unweightedNorm,two_square]
  exact lintegral_congr fun p => by
    have hn : 0 ≤ faceLength P W θ p.val := Regional.length_nonneg R _ p.val
    rw [Real.enorm_of_nonneg hn,ENNReal.ofReal_pow hn]

theorem unweightedNorm_eq (W : Field R (m+1)) (D : Set R.M) :
    unweightedNorm P θ v W D =
      (∫⁻ p in Subtype.val ⁻¹' D, ENNReal.ofReal (faceLength P W θ p.val ^ 2)
        ∂unweightedMeasure P θ v) ^ (1 / 2 : ℝ) := by
  rw [← unweighted_square,← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero]

theorem unweightedNorm_bound (W : Field R (m+1)) (D : Set R.M) (h : ∀ p, 1/2 ≤ R.n p) :
    (1/2 : ℝ≥0∞) * unweightedNorm P θ v W D ^ 2 ≤ faceNorm P W D θ v ^ 2 := by
  have hm := Measure.restrict_mono_measure (unweighted_le P θ v h) (Subtype.val ⁻¹' D)
  rw [Measure.restrict_smul] at hm
  rw [unweightedNorm,faceNorm,two_square,two_square,← smul_eq_mul,← lintegral_smul_measure]
  exact lintegral_mono' hm le_rfl

theorem unweightedFlux_le (ph : Fin n → UnitPhase R) (W : Field R (m+1)) (D : Set R.M)
    (h : ∀ p, 1/2 ≤ R.n p) :
    (1/2 : ℝ≥0∞) * unweightedFlux ph W D ^ 2 ≤ flux ph W D ^ 2 := by
  simp only [unweightedFlux,flux,ENNReal.iSup_pow_of_ne_zero (show (2:ℕ) ≠ 0 by decide),
    ENNReal.mul_iSup]
  exact iSup_mono fun i => iSup_mono fun θ => iSup_mono fun v =>
    unweightedNorm_bound (ph i) θ v W D h

theorem unweightedFlux_bound {M η : ℝ} (B : SignedWitness true M η)
    (W : Field B.R (m+1)) (D : Set B.R.M) :
    (1/2 : ℝ≥0∞) * unweightedFlux B.phases W D ^ 2 ≤ flux B.phases W D ^ 2 :=
  unweightedFlux_le _ W D B.bounds.lapse

end Curvature.Registration.Family
