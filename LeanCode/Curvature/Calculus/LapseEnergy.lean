import Curvature.Calculus.LapseEnergy.Identity

/-!
# Energy of a smooth lapse normalized at infinity

Part 3, Lemma 13.15 (`st:fd013-1:classical-lapse-energy`). The
conclusions concern the original Borel volume and the ordinary
classical differential. The potential only enters through its
nonnegativity, integrability and the pointwise equation.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure laplacian)
open Hilbert Hilbert.ManifoldEnergy
open LapseEnergy (w)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n V : M → ℝ} {S : ℝ}

structure LapseEnergy.Bounds (hs : SobolevBound hg S) (n V : M → ℝ) : Prop where
  range : ∀ x, n x ∈ Icc (0:ℝ) 1
  value : MemLp (w n) 6 (volumeMeasure hg)
  derivative : MemLp (hg.differentialNorm n) 2 (volumeMeasure hg)
  length : hg.differentialNorm (w n) = hg.differentialNorm n
  realization : ∃ u : Space hs, ⇑u.value =ᵐ[volumeMeasure hg] w n ∧
    ∀ᵐ x ∂volumeMeasure hg, covector u x = mvfderiv I (w n) x
  sobolev : (eLpNorm (w n) 6 (volumeMeasure hg)).toReal ≤
    S * (eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg)).toReal
  product : Integrable (fun x => V x * n x * w n x) (volumeMeasure hg)
  energy : (eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg)).toReal ^ 2 =
    ∫ x, V x * n x * w n x ∂volumeMeasure hg
  bound : (∫ x, V x * n x * w n x ∂volumeMeasure hg) ≤ (eLpNorm V 1 (volumeMeasure hg)).toReal
  tests : ∀ ε > 0, ∃ z : Hilbert.ManifoldEnergy.tests M,
    (∀ x, w n x - z.val x ∈ Icc (0:ℝ) (2*ε)) ∧
    (∫ x in {x | 2*ε ≤ w n x}, hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg) ≤
      (eLpNorm V 1 (volumeMeasure hg)).toReal ∧
    (eLpNorm (hg.differentialNorm z.val) 2 (volumeMeasure hg)).toReal ^ 2 ≤
      (eLpNorm V 1 (volumeMeasure hg)).toReal

theorem classical_lapse_energy (hs : SobolevBound hg S)
    (hn : ContMDiff I R ∞ n) (hv : ∀ x, 0 ≤ V x)
    (hi : Integrable V (volumeMeasure hg)) (he : ∀ x, laplacian hg n x = V x * n x)
    (hl : Tendsto n (cocompact M) (𝓝 1)) : LapseEnergy.Bounds hs n V := by
  have H : LapseEnergy.Data hg n V :=
    ⟨hn,hi,hv,he,LapseEnergy.order hs hn hv he hl,(LapseEnergy.levels hl).2.2⟩
  have hh : hg.differentialNorm (w n) = hg.differentialNorm n :=
    LapseEnergy.complement_length hg hn
  refine ⟨H.range,(H.graph hs).value,hh ▸ H.norm_mem hs,hh,H.realization hs,H.sobolev hs,
    H.product H.smooth_w.continuous H.range_w,H.energy hs,H.integral_le,fun ε hε =>
      ⟨H.levelTest hε,?_,H.above hε,H.test_square hε⟩⟩
  exact fun x => ⟨sub_nonneg.mpr (H.test_range hε x).2,
    (LapseEnergy.approx hε x (H.range_w x).1).2.2⟩

end Curvature.Green
