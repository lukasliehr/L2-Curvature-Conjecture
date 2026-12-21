import Curvature.Terminal.Cap.Comparison
import Curvature.Harmonic.SmallBalls
import Curvature.Registration.TerminalCover.Chart
import Curvature.Registration.SignedReference

/-!
# Uniform scale for the harmonic cap

Lemma 125.6 (`st:fd188-1:cap-data`). The smallness threshold uses
the fixed extension choice, the target size and numerical constants
alone. Both input fields use one and the same chart at scale r.
-/

open Filter MeasureTheory Metric Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix volumeMeasure)
open Harmonic.ExteriorChart (hnorm memSobolev_of_hnorm)
open Extension.Classical (Choices Setup ReferenceData)
open Extension.Classical.Final (extensionConstant extensionConstant_ge)
open Weighted (unweightedNorm)
open Registration (joined)
open Harmonic.SmallBalls (SmallChart)

variable {c : Choices} (S : Setup c) (cStar Cext η : ℝ)

def constant : ℝ := max Cext (extensionConstant S.C_low)

def tolerance : ℝ :=
  min (1/20) (min (S.δ_star/6) (min (cStar*η/(6*constant S Cext)) (η/6)))

theorem constant_pos : 0 < constant S Cext :=
  (by norm_num : (0:ℝ) < 2).trans_le ((extensionConstant_ge S.C_low_ge).trans (le_max_right _ _))

variable {cStar Cext η}

theorem tolerance_pos (hc : 0 < cStar) (Cext : ℝ) (hη : 0 < η) :
    0 < tolerance S cStar Cext η := by
  have hh := S.δ_star_range.1
  have hm := constant_pos S Cext
  unfold tolerance
  positivity

theorem tolerance_bounds (hc : 0 < cStar) (Cext : ℝ) (hη : 0 < η) :
    let δ := tolerance S cStar Cext η
    δ ≤ 1/20 ∧ δ < S.δ_star ∧ 3*δ ≤ η/2 ∧
      extensionConstant S.C_low * δ ≤ cStar*η / 6 := by
  intro δ
  obtain ⟨hl,hm,hu,hv⟩ : δ ≤ 1/20 ∧ δ ≤ S.δ_star/6 ∧
      δ ≤ cStar*η/(6*constant S Cext) ∧ δ ≤ η/6 := by
    simp only [← le_min_iff]
    exact le_rfl
  have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 6) (constant_pos S Cext))).mp hu
  refine ⟨hl,by linarith [S.δ_star_range.1],by linarith,?_⟩
  have h := le_max_right Cext (extensionConstant S.C_low)
  have hh := mul_le_mul_of_nonneg_right h (tolerance_pos S hc Cext hη).le
  change extensionConstant S.C_low * δ ≤ constant S Cext * δ at hh
  linarith

variable {F : X → Block} {s : ℕ} {R r : ℝ}

theorem restriction (hf : ContDiffOn ℝ ∞ F (ball 0 R))
    (hB : hnorm (Sobolev.Ball.region 0 R) s F < ⊤) (hr : r ≤ R) :
    unweightedNorm (Weighted.ball r) s F ≤ hnorm (Sobolev.Ball.region 0 R) s F ∧
      H s r (matrix F) ≤ 3 * hnorm (Sobolev.Ball.region 0 R) s F := by
  have he : Sobolev.Ball.region 0 R = Weighted.ball R :=
    TopologicalSpace.Opens.ext (ball_eq R).symm
  rw [he] at hB ⊢
  have hf' : ContDiffOn ℝ ∞ F (Weighted.ball R : Set X) := by rwa [ball_eq]
  have hm := (memSobolev_of_hnorm hf' hB).1
  have hu := (scalar_mono hr hm).trans (scalar_comparison hm)
  have hs : Weighted.ball r ≤ Weighted.ball R := fun _ hx => lt_of_lt_of_le hx hr
  exact ⟨hu,(matrix_comparison (hm.restrict hs) (hu.trans_lt hB)).trans (mul_le_mul_right hu _)⟩

theorem selected_size (hc : 0 < cStar) (Cext : ℝ) (hη : 0 < η)
    (Z : ReferenceData S) (hz : Z.input.δ ≤ ENNReal.ofReal (tolerance S cStar Cext η)) :
    (joined Z).size ≤ ENNReal.ofReal (cStar * η / 2) := by
  have he := (tolerance_bounds S hc Cext hη).2.2.2
  have ha := extensionConstant_ge S.C_low_ge
  refine Z.conclusion.2.1.1.trans ((mul_le_mul_right hz _).trans ?_)
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ extensionConstant S.C_low)]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_pos hc hη])

end Curvature.Terminal.Cap
