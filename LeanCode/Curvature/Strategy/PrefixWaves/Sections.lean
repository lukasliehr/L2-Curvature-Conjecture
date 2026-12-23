import Curvature.Optical.Lapse.Bounds.Sheet
import Curvature.Optical.Lapse.Trace
import Curvature.ProductSlab.Faces
import Curvature.Strategy.PrefixWaves.Slices
import Curvature.Strategy.Provisional.AngularData
import Curvature.Strategy.SignedFamily.Section

/-!
# The section bound on a labelled prefix

For `st:fd152-2:wave-norms`. If a chart of a slice maps the plane `{x⁰ = v}` onto the section
`{w = c}`, then the induced area of the section is the area of this plane. The transverse trace
lemma in a chart of comparison K gives `‖f‖_{L⁴(P_t)}⁴ ≤ 4K³‖f‖₆³‖df‖₂` for functions with values
in a Euclidean space, in particular for real and for complex functions. On a prefix the inverse
angular charts have comparison two, and `-v_σ = c` is the level `-c` of their first coordinate.
This gives the constant 32 on every section, including the sections of both caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Bel.Phase (split)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Lapse (ChartData.area ChartData.plane ChartData.plane_smooth ChartData.plane_spatial
  derivativeLength derivativeLength_frame trace_array)
open Optical.NormalizedPhase (AngularBasis)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Window Face)
open Provisional
open Restart.Completed (length pair_frame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,Space)
local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Slice

variable {S : ℝ} (D : Data S) (W : Window S) {σ : Sign} {θ : Sphere} {c v K : ℝ}

/-- The induced area of a section is the area of the coordinate plane which parametrizes it. -/
theorem area_plane (r : W.J) (e : Space ≃ₘ^∞⟮S₃,S₃⟯ Space)
    (he : ∀ x, D.w W σ θ (r,e x) = c ↔ x 0 = v) :
    D.area W σ θ c r = ChartData.area (D.riemannian (D.time W r)) e v := by
  have h := D.null W σ θ
  letI := (h.embedded r c).charted
  letI := (h.embedded r c).manifold
  have hG : inducedField S₃ Optical.NormalizedPhase.Interval.model (slice r) (D.metric W) =
      D.g (D.time W r) := D.slice_metric W r
  have hR := ChartData.plane_spatial (D.riemannian (D.time W r)) e v
  have hi : Topology.IsEmbedding (ChartData.plane e v) := by
    have hs : Topology.IsEmbedding (fun w : R₂ => (v,w)) :=
      Topology.IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ => rfl) continuous_snd
        (Continuous.prodMk_right v)
    exact (e.toHomeomorph.isEmbedding.comp split.toHomeomorph.isEmbedding).comp hs
  have hn (x : R₂) : Function.Injective (mfderiv 𝓘(ℝ,R₂) S₃ (ChartData.plane e v) x) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    by_contra hc
    have hq := hR.positive x w hc
    rw [inducedField_apply,hw,map_zero] at hq
    exact lt_irrefl _ hq
  have hz (z : ℝ × R₂) : (split z : Space) 0 = z.1 :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) 0 z.1 z.2.ofLp
  have hr : range (Subtype.val : h.sectionDomain r c → Space) = range (ChartData.plane e v) := by
    ext x
    rw [Subtype.range_val]
    constructor
    · rintro ⟨-,hx⟩
      obtain ⟨y,rfl⟩ := e.surjective x
      obtain ⟨⟨a,w⟩,rfl⟩ := split.surjective y
      have ha : a = v := (hz (a,w)).symm.trans ((he _).mp hx)
      exact ⟨w,by rw [← ha]; rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨mem_univ _,(he _).mpr (hz (v,w))⟩
  have hd : inducedField 𝓘(ℝ,R₂) Optical.NormalizedPhase.Interval.model (h.sectionInclusion r c)
      (D.metric W) = inducedField 𝓘(ℝ,R₂) S₃ (Subtype.val : h.sectionDomain r c → Space)
        (D.g (D.time W r)) := (h.section_metric_eq r c).trans (by rw [hG])
  have hR' : IsRiemannian 𝓘(ℝ,R₂) (inducedField 𝓘(ℝ,R₂) S₃
      (Subtype.val : h.sectionDomain r c → Space) (D.g (D.time W r))) := hd ▸ h.section_metric r c
  refine (congrArg (fun m => Measure.map Subtype.val m)
    (Coarea.volume_congr (h.section_metric r c) hR' hd)).trans ?_
  exact Coarea.area_same_range (h.embedded r c).inclusion_smooth (ChartData.plane_smooth e v)
    Topology.IsEmbedding.subtypeVal hi (h.embedded r c).inclusion_injective_deriv hn hr hR' hR

/-- The derivative length of a function with values in a Euclidean space is the metric length of its
differential. -/
theorem derivativeLength_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : W.J)
    {f : Space → E} (x : Space) : derivativeLength (D.riemannian (D.time W r)) f x =
      length (D.form W r x) (fderiv ℝ f x) := by
  obtain ⟨b,-,hb⟩ := D.exists_legs W (r,x)
  let b' : Basis (Fin 3) ℝ (TangentSpace S₃ x) := b
  have hb' : Observer.OrthoFrame (D.g (D.time W r) x).toBilinForm b' := hb
  rw [derivativeLength_frame (D.riemannian (D.time W r)) b' hb',length,pair_frame hb]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun L : Space →L[ℝ] E => ‖L (b i)‖ ^ 2) mfderiv_eq_fderiv

/-- The trace bound on a section for functions with values in a Euclidean space. -/
theorem section_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : W.J)
    (e : Space ≃ₘ^∞⟮S₃,S₃⟯ Space) (he : ∀ x, D.w W σ θ (r,e x) = c ↔ x 0 = v) (hK : 1 ≤ K)
    (hc : ∀ x, SpatialCap.Comparable K (inducedField S₃ S₃ e (D.g (D.time W r)) x)) {f : Space → E}
    (hf : ContDiff ℝ 1 f) (h₆ : eLpNorm f 6 (D.μ (D.time W r)) < ⊤)
    (h₂ : MemLp (derivativeLength (D.riemannian (D.time W r)) f) 2 (D.μ (D.time W r))) :
    eLpNorm f 4 (D.area W σ θ c r) ^ 4 ≤ ENNReal.ofReal (4 * K ^ 3) *
      eLpNorm f 6 (D.μ (D.time W r)) ^ 3 *
        eLpNorm (derivativeLength (D.riemannian (D.time W r)) f) 2 (D.μ (D.time W r)) := by
  have o₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have o₄ : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have o₆ : ENNReal.ofReal ((4-1) * (2/(2-1))) = 6 := by
    rw [show ((4:ℝ)-1) * (2/(2-1)) = 6 by norm_num]
    exact ENNReal.ofReal_ofNat 6
  have H := trace_array (D.riemannian (D.time W r)) e hK hc (m := 4) (p := 2) (by norm_num)
    one_lt_two hf.contMDiff (by rw [o₆]; exact ⟨hf.continuous.aestronglyMeasurable,h₆⟩)
    (by rw [o₂]; exact h₂)
  have H' := (le_iSup (fun a => eLpNorm f (ENNReal.ofReal 4)
    (ChartData.area (D.riemannian (D.time W r)) e a) ^ (4:ℝ)) v).trans H
  rw [o₆,o₂,o₄,show ((4:ℝ)-1) = (3:ℕ) by norm_num,ENNReal.rpow_natCast,
    show (4:ℝ) = (4:ℕ) by norm_num,ENNReal.rpow_natCast,← area_plane D W r e he] at H'
  refine H'.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (zero_le_one.trans hK),o₄]
  rfl

end Slice
end Curvature.Strategy.PrefixWaves
