import Curvature.Green.Energy.Covector

/-!
# Integrable pairings with compact covectors

Represent the raised covector in the same measurable orthonormal
frame as the energy differential. Its length is the metric dual
length even when the frame has no pointwise continuity. The two
Hölder bounds hold for every energy element, hence also for the
errors of any approximating sequence of tests.

See `st:green:conventions`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {q : Covector M}
local notation "T" => (fun x : M => TangentSpace I x)

include hg in
theorem SmoothCovector.length_continuous (hq : SmoothCovector q) :
    Continuous (covectorLength g q) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContinuousRiemannianBundle X T :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff.continuous,fun _ _ _ => rfl⟩
  have hc := (hq.sharp_smooth hg).continuous
  have hh := Continuous.inner_bundle (F := X) (b := id) (v := sharp g q) (w := sharp g q) hc hc
  apply hh.sqrt.congr
  intro x
  rw [covectorLength_eq hg,← hg.bundleMetric_inner]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

theorem CompactCovector.length_mem (hq : CompactCovector q) (p : ℝ≥0∞) :
    MemLp (covectorLength g q) p (volumeMeasure hg) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  exact (hq.smooth.length_continuous hg).memLp_of_hasCompactSupport (hq.length_compact (g := g))

theorem CompactCovector.delta_mem (hq : CompactCovector q) (p : ℝ≥0∞) :
    MemLp (delta hg q) p (volumeMeasure hg) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  exact (hq.smooth.delta_smooth hg).continuous.memLp_of_hasCompactSupport (hq.delta_compact hg)

namespace Energy

def coords (hg : IsRiemannian I g) (q : Covector M) : M → X :=
  letI : RiemannianBundle T := hg.tangentMetric
  (frame hg).toCoords (sharp g q)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
theorem coords_norm (q : Covector M) (x : M) :
    ‖coords hg q x‖ = covectorLength g q x := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact ((frame hg).norm_toCoords (sharp g q) x).trans
    ((hg.tangent_norm _ _).trans (covectorLength_eq hg q x).symm)

theorem coords_mem (hq : CompactCovector q) : MemLp (coords hg q) 2 (volumeMeasure hg) := by
  letI : RiemannianBundle T := hg.tangentMetric
  have hm : Measurable (coords hg q) :=
    (frame hg).measurable_toCoords (Sections.of_continuous (hq.smooth.sharp_smooth hg).continuous)
  exact (hq.length_mem hg 2).mono hm.aestronglyMeasurable
    (.of_forall fun x => (coords_norm hg q x).le.trans (le_abs_self _))

variable {hg} {S : ℝ} {h : SobolevBound hg S}

theorem pointwise_pair (u : Space h) (q : Covector M) (x : M) :
    pair g (covector u) q x = ⟪u.differential x,coords hg q x⟫ := by
  letI : RiemannianBundle T := hg.tangentMetric
  have he := ((frame hg).iso x).inner_map_map (raised u x) (sharp g q x)
  have hh : (frame hg).iso x (raised u x) = u.differential x :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hh] at he
  rw [pair_eq hg,sharp,← raised_eq]
  refine Eq.trans ?_ he.symm
  exact (congrArg (fun k : BilinearField I M => k x (raised u x) (sharp g q x))
    hg.bundleMetric_inner).symm

theorem pair_bounds (u : Space h) (hq : CompactCovector q) :
    Integrable (pair g (covector u) q) (volumeMeasure hg) ∧
      (∫ x, |pair g (covector u) q x| ∂volumeMeasure hg) ≤
        ‖u‖ * (eLpNorm (covectorLength g q) 2 (volumeMeasure hg)).toReal := by
  have hm := coords_mem hg hq
  obtain ⟨hi,_,hb⟩ := inner_pairing (f := u.differential) EventuallyEq.rfl hm.coeFn_toLp.symm
  have he : pair g (covector u) q = fun x => ⟪u.differential x,coords hg q x⟫ :=
    funext (pointwise_pair u q)
  rw [he]
  refine ⟨hi,?_⟩
  rw [EnergySpace.norm_differential,Lp.norm_def,eLpNorm_congr_ae hm.coeFn_toLp,
    ← eLpNorm_norm (f := coords hg q)] at hb
  simpa only [coords_norm] using hb

theorem delta_bounds (u : Space h) (hq : CompactCovector q) :
    Integrable (fun x => u.value x * delta hg q x) (volumeMeasure hg) ∧
      (∫ x, |u.value x * delta hg q x| ∂volumeMeasure hg) ≤
        ‖u.value‖ * (eLpNorm (delta hg q) (6/5) (volumeMeasure hg)).toReal := by
  have hm := hq.delta_mem hg (6/5)
  have hc : ENNReal.HolderConjugate 6 (6/5) :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨_,_,hi,_,he,hb⟩ := scalar_pairing (f := u.value)
    (by simpa only [inv_one] using ENNReal.HolderTriple.inv_add_inv_eq_inv 6 (6/5) 1)
    EventuallyEq.rfl hm.coeFn_toLp.symm
  rw [Lp.norm_def (hm.toLp _),eLpNorm_congr_ae hm.coeFn_toLp] at hb
  exact ⟨hi,he.trans_le hb⟩

end Energy
end Curvature.Green
