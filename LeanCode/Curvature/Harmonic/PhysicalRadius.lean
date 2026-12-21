import Curvature.Harmonic.RadiusTheorem
import Curvature.Harmonic.Sample
import Curvature.Introduction.VolumeRadius

/-!
# One physical radius for all centres and rescalings

For `st:fd036-1:uniform-harmonic-chart` use the radius theorem
on the unit ball at each centre. First select a chart at half the
uniform lower bound, then rescale that same chart for any requested
positive scale. This also covers an unattained or infinite supremum.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open LimitNotation

local notation "I" => 𝓘(ℝ,X)
variable {v ε r : ℝ}

/-- The radius depends only on the numerical input parameters. -/
def physicalRadius (P : ℝ) (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁) : ℝ :=
  (RadiusTheorem.constant (⟨v,hv⟩,⟨ε,he⟩)).val / (2 * (2 + P^2))

theorem physicalRadius_pos (P : ℝ) (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁) :
    0 < physicalRadius P hv he :=
  div_pos (RadiusTheorem.constant _).property.1 (by positivity)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {P : ℝ}
    (hP : 0 ≤ P) (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁)
    (hc : hg.LengthComplete) (hvol : ENNReal.ofReal v ≤ volumeRadius hg 1)
    (hric : ricciSize hg univ ≤ ENNReal.ofReal P)

include hP hc hvol hric

theorem physical_chart (p : M) :
    let ρ := physicalRadius P hv he
    (∃ χ, IsHarmonicChart hg p ρ ε χ) ∧ IsCompact (closedBall hg p ρ) := by
  intro ρ
  have hρ : 0 < ρ := physicalRadius_pos P hv he
  have hb (q : M) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (2 * (1/2:ℝ)))
      (_ : hg.spatialBall q s ⊆ hg.spatialBall p (2 * (1/2:ℝ))) :
      ENNReal.ofReal (v * s^3) ≤ volumeMeasure hg (hg.spatialBall q s) := by
    rw [ENNReal.ofReal_mul hv.le]
    exact (volumeRadius.le_iff hg).mp hvol q s (by norm_num at hs; exact hs)
  let A := ricciSize hg (hg.spatialBall p (2 * (1/2:ℝ)))
  let C := (RadiusTheorem.constant (⟨v,hv⟩,⟨ε,he⟩)).val
  have hC : 0 < C := (RadiusTheorem.constant _).property.1
  have hA : A.toReal ≤ P :=
    ENNReal.toReal_le_of_le_ofReal hP ((ricciSize_mono hg (subset_univ _)).trans hric)
  have hl := (radius_lower_bound hg hv he (by norm_num : (0:ℝ) < 1/2) (.inl hc) hb).2
  have hle : 2*ρ ≤ C * (1/2) / (1 + (1/2) * A.toReal^2) := by
    calc
      _ = C / (2+P^2) := by unfold ρ physicalRadius C; field_simp
      _ ≤ C / (2+A.toReal^2) := by gcongr
      _ = _ := by field_simp
  refine ⟨chart_below hρ (lt_of_lt_of_le ?_ hl),?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.le).mpr
      ((by linarith : ρ < 2*ρ).trans_le hle)
  · simpa only [closedBall,and_iff_right hρ.le] using hg.compact_length_ball hc p hρ.le

theorem uniform_harmonic_chart (p : M) (hr : 0 < r) :
    let ρ := physicalRadius P hv he
    (∃ χ, IsHarmonicChart (rescaled_metric hg hr) p (ρ/r) ε χ) ∧
      IsCompact (closedBall (rescaled_metric hg hr) p (ρ/r)) := by
  intro ρ
  obtain ⟨⟨χ,hχ⟩,hk⟩ := physical_chart hg hP hv he hc hvol hric p
  rw [closedBall_scale hg hr,mul_div_cancel₀ _ hr.ne']
  exact ⟨⟨_,by rw [div_eq_inv_mul]; exact hχ.rescaled hr⟩,hk⟩

end Curvature.Harmonic
