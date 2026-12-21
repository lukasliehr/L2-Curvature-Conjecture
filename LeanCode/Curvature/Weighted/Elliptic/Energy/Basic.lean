import Curvature.Weighted.Elliptic.Completion.Realization
import Curvature.Weighted.Elliptic.Hardy
import Curvature.Weighted.Elliptic.Operator
import Curvature.Hilbert.Inverse

/-!
# Weighted sources and the scalar energy equation

Definition 16.20(1)–(2) and the pairing used in Lemma 16.23.
The scalar functions are arbitrary almost everywhere representatives.
All three integrability requirements are included in the equation.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (pair covectorLength)
open Harmonic (volumeMeasure)
open Hilbert
open Hilbert.ManifoldEnergy (SobolevBound Space covector raised frame)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {S : ℝ} {h : SobolevBound hg S} {V f : M → ℝ}

/-- The weighted L² requirement for the energy equation. -/
def EnergySource (f : M → ℝ) : Prop := MemLp (fun p => A.w p * f p) 2 A.μ

structure Potential (V : M → ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ V
  nonneg : ∀ p, 0 ≤ V p
  weighted : MemLp (fun p => A.w p * V p) 2 A.μ

theorem Mixed.potential {A : AtlasData hg} (hV : A.Mixed V) : A.Potential V :=
  ⟨hV.smooth,hV.nonneg,hV.weighted⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem weight_ne (x : M) : A.w x ≠ 0 := (zero_lt_one.trans_le (A.w_one x)).ne'

theorem unweight (hf : A.EnergySource f) : MemLp f 2 A.μ := by
  have he : f = A.divWeight (fun p => A.w p * f p) := by
    funext p
    rw [CoreAtlas.divWeight,mul_div_cancel_left₀ _ (A.weight_ne p)]
  rw [he]
  refine MemLp.mono hf ?_ (.of_forall fun p => A.divWeight_le _ p)
  exact (show MemLp (fun p => A.w p * f p) 2 A.μ from hf).1.div₀
    A.w_smooth.continuous.aestronglyMeasurable

theorem source_local (hf : A.EnergySource f) :
    Green.LocalLp A.μ univ 2 f ∧ Green.LocalLp A.μ univ (3/2) f := by
  letI : IsLocallyFiniteMeasure A.μ := (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hh : Green.LocalLp A.μ univ 2 f := Green.LocalLp.of_memLp (A.unweight hf)
  exact ⟨hh,hh.mono_exponent ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    (by norm_num))⟩

structure EnergySolution (V f : M → ℝ) (u : Space h) : Prop where
  potential : A.EnergySource V
  nonneg : ∀ᵐ p ∂A.μ, 0 ≤ V p
  source : A.EnergySource f
  differential : ∀ z : Space h, Integrable (pair g (covector u) (covector z)) A.μ
  interaction : ∀ z : Space h, Integrable (fun p => V p * u.value p * z.value p) A.μ
  forcing : ∀ z : Space h, Integrable (fun p => f p * z.value p) A.μ
  equation : ∀ z : Space h, (∫ p, pair g (covector u) (covector z) p ∂A.μ) +
    (∫ p, V p * u.value p * z.value p ∂A.μ) = ∫ p, f p * z.value p ∂A.μ

omit [ConnectedSpace M] in
theorem differential_bound (u z : Space h) :
    Integrable (pair g (covector u) (covector z)) (volumeMeasure hg) ∧
    (∫ p, |pair g (covector u) (covector z) p| ∂volumeMeasure hg) ≤ ‖u‖ * ‖z‖ := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have he : pair g (covector u) (covector z) = fun p => ⟪u.differential p,z.differential p⟫ := by
    funext p
    rw [Green.pair_eq hg,Green.sharp,Green.sharp,← Hilbert.ManifoldEnergy.raised_eq,
      ← Hilbert.ManifoldEnergy.raised_eq]
    have hi := ((frame hg).iso p).symm.inner_map_map (u.differential p) (z.differential p)
    exact (hi.symm.trans (congrArg (fun k : BilinearField I M => k p (raised u p) (raised z p))
      hg.bundleMetric_inner)).symm
  rw [he]
  obtain ⟨hi,_,hb⟩ := EnergySpace.inner_representatives u z EventuallyEq.rfl EventuallyEq.rfl
  exact ⟨hi,hb⟩

end Curvature.Weighted.Elliptic.AtlasData
