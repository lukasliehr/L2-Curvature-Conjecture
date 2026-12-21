import Curvature.Registration.Global.Coarse
import Curvature.Registration.Global.InitialVolume
import Curvature.Introduction.Development.CurvatureContinuity.Labels

/-!
# Large balls and the common label volume

For `st:global-maximal:volume`, the inverse image of the terminal
ball contains the specified original ball. This estimate uses only
the original Borel volume pushed forward by the full normal flow.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Extension.Classical (Choices Setup)
local notation "S" => 𝓘(ℝ,X)
attribute [local instance] Temporal.Space.leaf_countable

namespace FamilyConstants
variable (F : FamilyConstants) {c : ℝ}

def ch := Real.exp (-3*Development.tolerance) * (4*π/3)
def CV (c : ℝ) := max 1 (max ((2*F.C₁ c)^3) (4*π/(3*ch)))

theorem ch_pos : 0 < ch := by unfold ch; positivity
theorem CV_ge (c : ℝ) : 1 ≤ F.CV c := le_max_left _ _
theorem CV_pos (c : ℝ) : 0 < F.CV c := zero_lt_one.trans_le (F.CV_ge c)
theorem CV_cube (c : ℝ) : (2*F.C₁ c)^3 ≤ F.CV c :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem one_le_C₁ (hc : 0 < c) : 1 ≤ F.C₁ c := F.C₂_ge.trans (F.C₁_ge hc)
theorem C₁_pos (hc : 0 < c) : 0 < F.C₁ c := zero_lt_one.trans_le (F.one_le_C₁ hc)
theorem CV_eight (hc : 0 < c) : 8 ≤ F.CV c := by
  refine le_trans ?_ (F.CV_cube c)
  calc
    (8:ℝ) = 2^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [F.one_le_C₁ hc]) _

end FamilyConstants

namespace StripWindow
variable {K v₀ : ℝ} (W : StripWindow K v₀)

theorem volume_flow (s t : W.J) :
    (W.dev.volume s).map (W.transport s t) = W.dev.volume t := by
  rw [← W.dev.volume_slice_map,Measure.map_map (W.transport s t).continuous.measurable
    (W.dev.slice s).continuous.measurable]
  have he : W.transport s t ∘ W.dev.slice s = W.dev.slice t :=
    funext fun x => congrArg (W.dev.slice t) ((W.dev.slice s).symm_apply_apply x)
  rw [he,W.dev.volume_slice_map]

theorem volume_image (s t : W.J) (A : Set (W.Original s)) :
    W.dev.volume t (W.transport s t '' A) = W.dev.volume s A := by
  rw [← W.volume_flow s t]
  have hm : MeasurableEmbedding (W.transport s t) := (W.transport s t).toHomeomorph.measurableEmbedding
  rw [hm.map_apply,Set.preimage_image_eq _ hm.injective]

theorem volume_test {s : W.J} (x : W.Original s) {ρ : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    ENNReal.ofReal ((W.dev.radius s).toReal * ρ^3) ≤
      W.dev.volume s ((W.dev.space.slab.slice_metric s).spatialBall x ρ) := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (W.dev.radius_upper s).2.1.ne]
  exact (volumeRadius.le_iff _).mp le_rfl _ _ hρ

theorem ball_iff {s : W.J} {x y : W.Original s} {ρ : ℝ} :
    y ∈ (W.dev.space.slab.slice_metric s).spatialBall x ρ ↔ W.dist s x y < ρ := by
  change _ < ENNReal.ofReal ρ ↔ _
  rw [← W.ofReal_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (show 0 ≤ W.dist s x y from ENNReal.toReal_nonneg)]

end StripWindow

namespace Family.Overlap
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    {ι : Type*} {I : ι → Base W F A} (h : Overlap I)
include h

theorem large_ball {cΩ : ℝ} (hc : 0 < cΩ) (ht : W.b.val-W.a.val ≤ cΩ * W.r)
    (y : W.Original W.b) {ρ : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hlarge : 2*F.C₂*(W.b.val-W.a.val) ≤ ρ) :
    ENNReal.ofReal (((W.dev.radius W.a).toReal / F.CV cΩ) * ρ^3) ≤
      W.dev.volume W.b ((W.dev.space.slab.slice_metric W.b).spatialBall y ρ) := by
  let L := W.transport W.a W.b
  let b := ρ/(2*F.C₁ cΩ)
  have hc' := F.C₁_pos hc
  have hp := hρ.1
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨div_pos hp (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [F.one_le_C₁ hc,hρ.2])⟩
  let D := (W.dev.space.slab.slice_metric W.a).spatialBall (L.symm y) b
  have hsub : L '' D ⊆ (W.dev.space.slab.slice_metric W.b).spatialBall y ρ := by
    rintro _ ⟨q,hq,rfl⟩
    have H := h.coarse hc ht (L.symm y) q
    change W.dist W.b (L (L.symm y)) (L q) ≤ _ at H
    rw [L.apply_symm_apply] at H
    have hq' := W.ball_iff.mp hq
    have hlt : W.dist W.a (L.symm y) q * (2*F.C₁ cΩ) < ρ := (lt_div_iff₀ (by positivity)).mp hq'
    exact W.ball_iff.mpr (H.trans_lt (by linarith only [hlarge,hlt]))
  have H := measure_mono (μ := W.dev.volume W.b) hsub
  change W.dev.volume W.b (W.transport W.a W.b '' D) ≤ _ at H
  rw [W.volume_image] at H
  refine le_trans ?_ ((W.volume_test (L.symm y) hb).trans H)
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,show b = ρ/(2*F.C₁ cΩ) from rfl,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (F.CV_cube cΩ)

end Family.Overlap
end Curvature.Registration
