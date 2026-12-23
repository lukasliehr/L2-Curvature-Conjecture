import Curvature.Alignment.MatrixRoots
import Curvature.Elliptic.ScalarChart.Coefficients
import Curvature.Elliptic.ScalarChart.InitialLapse
import Curvature.Initial.Continuity.Frame
import Curvature.Optical.InitialCap.LowNorms

/-!
# The normalized lapse of a physical cap pair

Lemma `st:a16-optical-cap:lapse`. The low norms of the physical metric and
second form are linear in the size of the input. Interpolation and the
coefficient bounds reduce the lapse to the estimate for a chart metric near
the identity, where the source is quadratic in the second form.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Parabolic.Graph (Field Ambient form_dot)
open RicciCoordinates (Mat)
open Extension.Classical (Setup)
open Annulus (CutoffInput Parameters)
open DiagonalCaps (H1real)
open Sobolev (classicalGradient axis)
open Weighted (unweightedNorm euclideanConstant)
open Elliptic.ScalarChart (Metric tensorSquare)
open Elliptic.ReferenceChart (Orthonormal)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {S : Setup c} {p : Parameters S}

/-- The physical metric is a chart metric in the sense of the lapse estimate. -/
theorem chart_metric (D : CutoffInput p) : Metric D.h where
  smooth := D.physical_smooth.1
  symmetric x := isHermitian_iff_isSymm.mp ((Cap.physical D).positive x).isHermitian
  bounds x v := by
    rw [← form_dot]
    exact (Cap.elliptic D x).1 v

/-- All low norms of the physical pair are linear in the size. -/
theorem physical_low (p : Parameters S) : ∃ A : ℝ, 0 < A ∧ ∀ D : CutoffInput p,
    (∀ x, ‖D.h x - 1‖ ≤ A * D.d.η.toReal) ∧
    (∀ i j k, H1real (fun x => fderiv ℝ D.h x (axis i) j k) ≤
      ENNReal.ofReal (A * D.d.η.toReal)) ∧
    (∀ j k, H1real (fun x => D.l x j k) ≤ ENNReal.ofReal (A * D.d.η.toReal)) ∧
    eLpNorm (classicalGradient D.h) 3 volume ≤ ENNReal.ofReal (A * D.d.η.toReal) ∧
    eLpNorm D.l 2 volume ≤ ENNReal.ofReal (A * D.d.η.toReal) ∧
    eLpNorm D.l 6 volume ≤ ENNReal.ofReal (A * D.d.η.toReal) := by
  have hC := zero_lt_one.trans_le p.W.ge_one
  have he : (0:ℝ) ≤ euclideanConstant.toReal := ENNReal.toReal_nonneg
  have hB : 0 < 25 * p.W.C := by positivity
  refine ⟨(3 + 81*euclideanConstant.toReal) * (25 * p.W.C),by positivity,fun D => ?_⟩
  have hη : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ 25 * p.W.C * D.d.η.toReal := mul_nonneg hB.le hη
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := low_bounds D.physical_smooth.1 D.physical_smooth.2 hb
    (Cap.low_bound D)
  rw [mul_assoc]
  generalize 25 * p.W.C * D.d.η.toReal = b at *
  have hq := mul_nonneg he hb
  have m₁ : b ≤ (3 + 81*euclideanConstant.toReal) * b := by nlinarith only [hq,hb]
  have m₂ : b+2*b ≤ (3 + 81*euclideanConstant.toReal) * b := by nlinarith only [hq,hb]
  have m₃ : 27*(euclideanConstant.toReal * (b+2*b)) ≤ (3 + 81*euclideanConstant.toReal) * b := by
    nlinarith only [hq,hb]
  have m₄ : 9*(euclideanConstant.toReal * (b+2*b)) ≤ (3 + 81*euclideanConstant.toReal) * b := by
    nlinarith only [hq,hb]
  exact ⟨fun x => (h₁ x).trans m₁,fun i j k => (h₂ i j k).trans (ENNReal.ofReal_le_ofReal m₂),
    fun j k => (h₃ j k).trans (ENNReal.ofReal_le_ofReal m₂),h₄.trans (ENNReal.ofReal_le_ofReal m₃),
    h₅.trans (ENNReal.ofReal_le_ofReal m₁),h₆.trans (ENNReal.ofReal_le_ofReal m₄)⟩

open scoped MatrixOrder in
theorem root_gram {G : Mat 3} (hG : G.PosDef) : (CFC.sqrt G⁻¹)ᵀ * G * CFC.sqrt G⁻¹ = 1 := by
  have hp := Continuity.invRoot_pos hG
  have hs := isHermitian_iff_isSymm.mp hp.isHermitian
  have hu := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hh : G = (Continuity.invRoot G)⁻¹ ^ 2 := by
    rw [Matrix.inv_pow',Continuity.invRoot_sq hG,Matrix.inv_eq_left_inv
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'))]
  change (Continuity.invRoot G)ᵀ * G * Continuity.invRoot G = 1
  rw [hs.eq]
  conv_lhs => arg 1; arg 2; rw [hh]
  rw [sq,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul,Matrix.nonsing_inv_mul _ hu]

open scoped MatrixOrder in
theorem exists_frame {g : Field} (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    ∃ e : Field, ContDiff ℝ ∞ e ∧ Orthonormal g e := by
  refine ⟨fun x => CFC.sqrt (g x)⁻¹,contDiffOn_univ.mp (Alignment.MatrixRoots.field_smooth
    hg.contDiffOn fun x _ => hp x).2,?_⟩
  exact Elliptic.ScalarChart.orthonormal_iff.mpr fun x => root_gram (hp x)

/-- The lapse estimate, with constants depending only on the preparation.
The H¹ norm is the root of the squares of the L² norms of the two Cartesian
gradients. -/
theorem lapse (p : Parameters S) : ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧
    ∀ (D : CutoffInput p) (n : Ambient → ℝ), D.d.η.toReal ≤ η₀ → ContDiff ℝ ∞ n →
      Tendsto n (cocompact Ambient) (𝓝 1) →
      (∀ x, Harmonic.laplacian (chart_metric D).riemannian n x =
        n x * tensorSquare (chart_metric D) D.l x) →
      (∀ x, n x ∈ Icc (1/2:ℝ) 1) ∧
      H1real (classicalGradient n) + ⨆ x, ‖n x - 1‖ₑ ≤ ENNReal.ofReal (C * D.d.η.toReal^2) := by
  obtain ⟨A,hA,hD⟩ := physical_low p
  obtain ⟨C₁,hC₁,hc⟩ := Elliptic.ScalarChart.comparison.{0}
  obtain ⟨C,δ,hC,hδ,hl⟩ := Elliptic.ScalarChart.InitialLapse.initial_lapse
  have hκ := Elliptic.ScalarChart.Inverse.κ₀_pos
  let κ := Elliptic.ScalarChart.Inverse.κ₀
  refine ⟨min (κ / ((2+C₁)*A)) (δ / (3*A)),C*(3*A)^2,lt_min (by positivity) (by positivity),
    by positivity,fun D n hη hn ht he => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hD D
  have hp : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hκ' : (2+C₁)*A * D.d.η.toReal ≤ κ :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp (hη.trans (min_le_left _ _)))
  have hs : 3*A * D.d.η.toReal ∈ Icc 0 δ := ⟨by positivity,(mul_comm _ _).trans_le
    ((le_div_iff₀ (by positivity)).mp (hη.trans (min_le_right _ _)))⟩
  have hM := chart_metric D
  have hsmall : Elliptic.ScalarChart.Inverse.Small D.h := by
    have ha : eLpNorm (fun x => (D.h x)⁻¹ - 1) ⊤ volume ≤
        ENNReal.ofReal (2 * (A * D.d.η.toReal)) := by
      rw [eLpNorm_exponent_top]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ((hc _ hM).inverse x).trans
        (mul_le_mul_of_nonneg_left (h₁ x) (by norm_num)))
    have hb : eLpNorm (Elliptic.ScalarChart.b D.h) 3 volume ≤
        ENNReal.ofReal (C₁ * (A * D.d.η.toReal)) := by
      rw [ENNReal.ofReal_mul hC₁.le]
      exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x =>
        le_trans (le_add_of_nonneg_left (by positivity)) ((hc _ hM).coefficients x)) 3).trans
          (mul_le_mul_right h₄ _)
    refine (add_le_add ha hb).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((by ring : _ = (2+C₁)*A * D.d.η.toReal).trans_le hκ')
  have hsize : eLpNorm (classicalGradient D.h) 3 volume + eLpNorm D.l 2 volume +
      eLpNorm D.l 6 volume ≤ ENNReal.ofReal (3*A * D.d.η.toReal) := by
    refine (add_le_add (add_le_add h₄ h₅) h₆).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  obtain ⟨hr,hb⟩ := hl D.h D.l n _ hM hsmall D.physical_smooth.2 hn he ht hs hsize
  obtain ⟨e,hs',ho⟩ := exists_frame D.physical_smooth.1 (Cap.physical D).positive
  refine ⟨hr,?_⟩
  have hh := SelectedCartesian.h1 (f := classicalGradient n)
    ((Cap.gradient_smooth hn).of_le (by simp)) le_rfl le_rfl
  rw [show C*(3*A)^2 * D.d.η.toReal^2 = C*(3*A * D.d.η.toReal)^2 by ring]
  refine le_trans (add_le_add hh le_rfl) (le_trans ?_ (hb e hs' ho))
  rw [add_comm _ (⨆ x, ‖n x - 1‖ₑ),← add_assoc]
  refine (add_le_add ?_ le_rfl).trans (le_self_add.trans le_self_add)
  exact le_self_add.trans le_self_add

end Curvature.Optical.InitialCap
