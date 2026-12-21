import Curvature.SpatialCap.Cut.Limit
import Curvature.SpatialCap.Cut.Restriction
import Curvature.ScalarRegion.Sections

/-!
# Slice and closed-section estimates from graph values

Part 19, Lemma 128.2 (`st:a2-spatial-cap:cut`). Every smooth fill
fixes the closed cut, including its intersection with each optical
section. The final constant is independent of the array dimension,
face family, shift, time, and graph.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

open ScalarRegion.Sections (constant)
open Region (sliceForm)

def cutConstant (r₀ Λ : ℝ) := 2 * constant r₀ Λ * Λ^(5/2:ℝ)

theorem cutConstant_pos {r₀ Λ : ℝ} (hr : 0 < r₀) (hΛ : 1 ≤ Λ) : 0 < cutConstant r₀ Λ := by
  have := ScalarRegion.Sections.constant_pos hr hΛ
  have := zero_lt_one.trans_le hΛ
  unfold cutConstant
  positivity

theorem Cylinder.measure_eq (C : Cylinder p) (s : ℝ) :
    C.μ s = ScalarRegion.MetricNorm.measure (sliceForm C s) := rfl

theorem Face.area_eq (H : Face C) (s : ℝ) :
    H.area s = Optical.Lapse.area (H.y s) (sliceForm C s) H.v := rfl

namespace Setting

variable {ι : Type*} (S : Setting p ι) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {z : ChartPoint → E}
    {r₀ s : ℝ}

private theorem fill_bound (hr : 0 < r₀) (ht : r₀ ≤ p.R 0)
    (hz : ChartSmooth p.K z) (hs : s ∈ p.window) (n : ℕ) :
    eLpNorm (fun x => z (s,x)) 6 ((S.cylinder.μ s).restrict (S.region.cut s)) +
      Lorentz.two ((S.cylinder.μ s).restrict (S.region.cut s)) (fun x => z (s,x)) 6 +
      (⨆ i, eLpNorm (fun x => z (s,x)) 4
        (((S.faces i).area s).restrict ((S.faces i).cutSection S.region s))) ≤
      ENNReal.ofReal (2 * constant r₀ p.Λ) *
        ScalarRegion.MetricNorm.size (sliceForm S.cylinder s) (ball 0 (p.R s))
          (S.region.fill s n z) (fderiv ℝ (S.region.fill s n z)) := by
  let G := sliceForm S.cylinder s
  have h₀ := p.window_subset hs
  have hg : Continuous G := (Region.form_smooth S.cylinder h₀).continuous
  have hy (x : X) (v w : X) : G x v w = G x w v :=
    S.cylinder.symm (z := (s,x)) ⟨h₀,trivial⟩ _ _
  have hc (x : X) : Comparable p.Λ (G x) := S.cylinder.comparison (s,x) ⟨h₀,trivial⟩
  have hB := (Region.ball_sub hs).trans (ball_subset_ball (p.outer.trans p.margin).le)
  have hv := S.region.smooth_fill hs n hz
  have hR := ht.trans (p.radius hs).1
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,mul_assoc,two_mul]
  refine add_le_add ((S.region.fill_volume s n z).trans ?_) (iSup_le (fun i => ?_))
  · rw [S.cylinder.measure_eq]
    exact ScalarRegion.Sections.ball_norm (G := G) hr p.one_le hR isOpen_ball hB hv
      (fun x _ => hy x) (fun x _ => hc x) hg.continuousOn
  · let H := S.faces i
    refine (S.region.fill_section s n z H).trans ?_
    rw [H.area_eq]
    have he := ScalarRegion.Sections.section_norm (G := G) (H.y s) hr p.one_le hR isOpen_ball hB
      hv hy hc hg (H.comparison s h₀) H.v
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono
      (show H.closedSection s ⊆ closedBall (0:X) (p.R s) from inter_subset_right) le_rfl)).trans he

theorem cut (hr : 0 < r₀) (ht : r₀ ≤ p.R 0)
    (hz : ChartSmooth p.K z) (hs : s ∈ p.window) :
    eLpNorm (fun x => z (s,x)) 6 ((S.cylinder.μ s).restrict (S.region.cut s)) +
      Lorentz.two ((S.cylinder.μ s).restrict (S.region.cut s)) (fun x => z (s,x)) 6 +
      (⨆ i, eLpNorm (fun x => z (s,x)) 4
        (((S.faces i).area s).restrict ((S.faces i).cutSection S.region s))) ≤
      ENNReal.ofReal (cutConstant r₀ p.Λ) * (S.region.cutH1 s z + S.region.graphH1 z) := by
  refine (S.region.fill_limit hs hz ENNReal.ofReal_ne_top (S.fill_bound hr ht hz hs)).trans ?_
  have hp := ScalarRegion.Sections.constant_pos hr p.one_le
  have h₁ : 1 ≤ ENNReal.ofReal (p.Λ^(5/2:ℝ)) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow p.one_le (by norm_num))
  rw [cutConstant,ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * constant r₀ p.Λ),
    mul_assoc,mul_add (ENNReal.ofReal (p.Λ^(5/2:ℝ)))]
  exact mul_le_mul_right (add_le_add (le_mul_of_one_le_left zero_le h₁) le_rfl) _

end Setting
end Curvature.SpatialCap
