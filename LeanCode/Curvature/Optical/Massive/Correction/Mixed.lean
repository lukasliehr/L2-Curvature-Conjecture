import Curvature.Optical.Massive.Correction.Differentiation
import Curvature.Optical.Massive.Correction.Increment.Error
import Curvature.Optical.Massive.Correction.Bilinear.Apply

/-!
# Identification of the mixed error on the common time set

For `st:a16-massive:correction`, step 3. The derivative of the
corrected path minus the uncorrected gradient of the graph derivative
is the same field estimated by the four bilinear products. Intersect
the full time sets before choosing any spatial gradient representative.
-/

open Filter MeasureTheory Set TopologicalSpace Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open EnergyProduct (Base restrict)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open FaceTraces (CovectorData Data Estimates System V G)
open Differentiation (Paths)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {s C₀ h η : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹)
    (χ : Cutoff) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (D : Block W)
    {C B b m N R : ℝ} {M : ∀ t, Graph.Models D ((H.family hc).slice t) C}
    {z k : CovectorData s b} (S : System (H.family hc) M (Λ D) z)
    (d : Data s W m) {p : ℝ → FaceTraces.H W} {ξ : ℝ → V W} {w : ℝ → FaceTraces.H (G W)}

theorem mixed (hEst : Estimates S k d N)
    (hz : ∀ t : Time s, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => Increment.zeta H.toSetting (t,x))
    (hk : ∀ t : Time s, ⇑(FaceTraces.value (k.z t)) =ᵐ[volume] fun x => Bilinear.kappa H.toSetting (t,x))
    (hp : Paths S d p B ξ w) (hb : eLpNorm ξ 2 (time s) ≤ ENNReal.ofReal R)
    (hN : 0 ≤ N) (hR : 0 ≤ R) :
    ∃ v : Base → G W, MemLp v 2 (slab s) ∧
      Xq χ .two (restrict s v) ≤ ENNReal.ofReal (Bilinear.applyCost D C₀ * η * (N + R)) ∧
      ∀ᵐ t : Time s ∂intervalMeasure s, ⇑(w t - FaceTraces.grad (M t) (ξ t)) =ᵐ[volume]
        fun x => v (t,x) := by
  have hm := FaceTraces.Inputs.measure s
  have hξ := hp.mem.comp_measurePreserving hm
  have hn : eLpNorm (ξ ∘ Subtype.val) 2 (intervalMeasure s) ≤ ENNReal.ofReal R := by
    rwa [eLpNorm_comp_measurePreserving hp.mem.1 hm]
  obtain ⟨v,hv,he,ha⟩ := Bilinear.apply_estimates H hc χ S d hEst hz hk hξ hn hN hR
  refine ⟨v,hv,he,?_⟩
  have ht := hm.quasiMeasurePreserving.ae (Paths.rate H hc D hz hp)
  filter_upwards [ht,ha] with t ht' ha'
  rw [EnergySpace.clock_eq] at ht'
  obtain ⟨g,_,_,hg,_⟩ := hEst.sup t
  exact (Increment.error_ae H hc D (M := M) hz t (ξ t) (w t) _ (ht' g hg)).trans
    (ha' g hg).symm

end Curvature.Optical.Massive.Correction
