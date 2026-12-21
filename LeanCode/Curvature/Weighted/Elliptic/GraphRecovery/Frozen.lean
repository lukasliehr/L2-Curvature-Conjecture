import Curvature.Weighted.Elliptic.GraphRecovery.Radius
import Curvature.Weighted.Elliptic.GraphRecovery.Average
import Curvature.Analysis.CalderonZygmund.CutoffStep
import Curvature.Analysis.RadialCutoff

/-!
# Localized fourth powers on the coordinate support

For Lemma 16.30 use the same radial cutoff and oscillation
threshold on every ball meeting the chosen closed support. The
Hessian can have infinite global fourth power at this stage.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

open Curvature.Elliptic.CZ (cutoff_real)
open Curvature.Elliptic.CZ.Localization (constant)
open Sobolev (classicalGradient)
open RadialCutoff (η c₀)
open Mixed (unitIndex)

namespace GraphRecovery

def mainCost (Λ : ℝ) := 2 * ENNReal.ofReal (constant 4 Λ⁻¹ Λ)
def firstCost (Λ r : ℝ) :=
  42 * ENNReal.ofReal (constant 4 Λ⁻¹ Λ) * ENNReal.ofReal Λ * ENNReal.ofReal (c₀ * r⁻¹)

theorem jets {z : X → ℝ} (hz : LocalSobolev ⊤ 2 z) (O : Region) :
    ∀ᵐ x ∂vol O, gradient O z x = gradient ⊤ z x ∧ hessian O z x = hessian ⊤ z x := by
  filter_upwards [ae_all_iff.mpr fun i => hz.derivative_restrict (le_top : O ≤ ⊤)
      (α := unitIndex i) (by simp),ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      hz.derivative_restrict (le_top : O ≤ ⊤) (α := unitIndex i + unitIndex j) (by simp)]
      with x h₁ h₂
  exact ⟨PiLp.ext h₁,PiLp.ext fun i => PiLp.ext (h₂ i)⟩

end GraphRecovery
open GraphRecovery (mainCost firstCost)

def CoreAtlas.freezeCost (A : CoreAtlas M) (q : A.Index) (Λ : ℝ) (B : ℝ≥0∞) :=
  8 * (mainCost Λ + firstCost Λ (A.freezeRadius q Λ B))

theorem CoreAtlas.freezeCost_finite (A : CoreAtlas M) (q : A.Index) (Λ : ℝ) (B : ℝ≥0∞) :
    A.freezeCost q Λ B < ⊤ := by
  unfold freezeCost mainCost firstCost
  finiteness

namespace AtlasData
variable (A : AtlasData hg) (q : A.Index) {B : ℝ≥0∞} (hb : B < ⊤) (hle : A.Bg ≤ B)
    {z : X → ℝ} (hz : LocalSobolev ⊤ 2 z)
    (hf : MemLp (fun x => ∑ i, ∑ j, A.inverseField q x i j * hessian ⊤ z x i j) 4 volume)
    (hd : MemLp (gradient ⊤ z) 4 volume)
include hb hle hz hf hd

theorem frozen_ball {y : X}
    (hy : (Metric.ball y (A.freezeRadius q A.Λ B) ∩ A.zone q).Nonempty) :
    let r := A.freezeRadius q A.Λ B
    let μ := volume.restrict (Metric.ball y (2*r))
    eLpNorm (hessian ⊤ z) 4 (volume.restrict (Metric.ball y r)) ≤
      mainCost A.Λ * eLpNorm (fun x => ∑ i, ∑ j,
        A.inverseField q x i j * hessian ⊤ z x i j) 4 μ +
      firstCost A.Λ r * eLpNorm (gradient ⊤ z) 4 μ := by
  intro r μ
  let O : Region := ⟨Metric.ball y (2*r),Metric.isOpen_ball⟩
  let m := η y r (2*r)
  let F (U : Region) := fun x => ∑ i, ∑ j, A.inverseField q x i j * hessian U z x i j
  let P := fun x => m x * F O x
  let W := fun x => ‖classicalGradient m x‖ * ‖gradient O z x‖
  have hr : 0 < r := A.freeze_pos q B A.one
  have hs : r < 2*r := by linarith
  obtain ⟨hA,ha,hb'⟩ := A.freeze q hb hle hy
  obtain ⟨hc,hk,ht,hm,ho,hD⟩ := radial_cutoff (Or.inr rfl) y hr hs
  have hj := GraphRecovery.jets hz O
  have he : F O =ᵐ[μ] F ⊤ := hj.mono fun _ hx => by simp only [F,hx.2]
  have hp : ∀ᵐ x ∂μ, ‖P x‖ ≤ ‖F ⊤ x‖ := by
    filter_upwards [he] with x hx
    dsimp only [P]
    rw [norm_mul,Real.norm_of_nonneg (hm x).1,hx]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm x).2
  have hi : MemLp P 4 μ := (hf.restrict _).mono
    (hc.continuous.aestronglyMeasurable.mul ((hf.restrict _).ae_eq he.symm).1) hp
  have hw : ∀ᵐ x ∂μ, ‖W x‖ ≤ c₀ * r⁻¹ * ‖gradient ⊤ z x‖ := by
    filter_upwards [hj] with x hx
    have hg : ‖classicalGradient m x‖ ≤ c₀ * (2*r-r)⁻¹ := (hD x).1
    rw [show 2*r-r=r by ring] at hg
    dsimp only [W]
    rw [Real.norm_of_nonneg (by positivity),hx.1]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have hw' : MemLp W 4 μ := (hd.restrict _).of_le_mul
    ((Sobolev.classicalGradient_continuous (hc.of_le (by simp))).norm.aestronglyMeasurable.mul
      ((hd.restrict _).ae_eq (hj.mono fun _ hx => hx.1.symm)).1.norm) hw
  have hh := cutoff_real (O := O) (by norm_num : (2:ℝ) ≤ 4) hA ha hb' (hz.restrict le_top)
    hc hk ht (by rw [ENNReal.ofReal_ofNat]; exact hi) (by rw [ENNReal.ofReal_ofNat]; exact hw')
  dsimp only at hh
  rw [ENNReal.ofReal_ofNat] at hh
  have hm' : Metric.ball y r ⊆ (O : Set X) := Metric.ball_subset_ball hs.le
  refine le_trans ?_ (hh.trans (add_le_add (mul_le_mul_right (eLpNorm_mono_ae hp) _) ?_))
  · refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hm'))
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      hj.filter_mono (ae_mono (Measure.restrict_mono_set _ hm'))] with x hx hx'
    rw [ho hx,one_smul,hx'.2]
  · rw [GraphRecovery.firstCost,mul_assoc _ (ENNReal.ofReal (c₀ * r⁻¹))]
    exact mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw _) _

theorem frozen_recovery (hs : hessian ⊤ z =ᵐ[volume.restrict (A.zone q)ᶜ] 0) :
    eLpNorm (hessian ⊤ z) 4 volume ≤ A.freezeCost q A.Λ B *
      (eLpNorm (fun x => ∑ i, ∑ j, A.inverseField q x i j * hessian ⊤ z x i j) 4 volume +
        eLpNorm (gradient ⊤ z) 4 volume) := by
  have hm := hz.hessian_local.aestronglyMeasurable
  rw [vol_top] at hm
  refine (GraphRecovery.average (A.freeze_pos q B A.one) hm hf.1 hd.1 (A.closed_image q) hs
    (fun _ hy => A.frozen_ball q hb hle hz hf hd hy)).trans ?_
  rw [CoreAtlas.freezeCost,mul_assoc (8:ℝ≥0∞)]
  apply mul_le_mul_right
  rw [mul_add]
  exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

end AtlasData
end Curvature.Weighted.Elliptic
