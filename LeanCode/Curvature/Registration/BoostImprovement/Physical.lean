import Curvature.Registration.TiltedK
import Curvature.Registration.BoostDerivatives.Matched
import Curvature.Registration.MatchedData

/-!
# Physical lengths on graph slices

For `st:fd034-2:boost-improvement`, restrict the matched bounds to one
leaf. The physical second form has measurable norm, since it is the
restriction of the observer norm of its regular spatial extension.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace MatchedData

def sliceK (s : J) (x : Leaf J t s) :=
  (d.physical.slice_riemannian s).tensorNorm (Tensor.ofFormField (d.physical.second s) x)

theorem sliceK_nonneg (s : J) (x : Leaf J t s) : 0 ≤ d.sliceK s x :=
  Real.sqrt_nonneg _

theorem sliceK_continuous (s : J) : Continuous (d.sliceK s) := by
  let L := d.physical.space.slab
  have hc := L.metric.continuous_observerNorm_regular (j := id) (T := normal I g t) continuous_id
    (fun x => normal_unit (L.timelike x)) L.normal_continuous
    (extendedSecond_regular I L.metric t d.smooth.1.atlas d.smooth.1.clock L.timelike (finBasis ℝ E))
  apply (hc.comp (L.smooth s).continuous).congr
  intro x
  exact Boost.observer_second_leaf L.metric L.dimension d.smooth.1.clock L.timelike
    ((L.smooth s).mdifferentiable (by simp) x) (fun q => q.property) (d.physical.slice_riemannian s)

theorem log_le (s : J) (x : Leaf J t s) :
    (d.physical.slice_riemannian s).tensorNorm (capDlog I g J t s x) ≤ p.κ := by
  apply (ENNReal.ofReal_le_ofReal_iff p.kappa_nonneg).mp
  have hh : d.physical.logSup ≤ ENNReal.ofReal p.κ := le_add_self.trans d.physical_bound
  refine le_trans ?_ hh
  refine le_iSup_of_le s ?_
  exact le_iSup_of_le x le_rfl

theorem reference_log_le (s : J') (x : Leaf J' τ s) :
    (d.reference.spatial s).tensorNorm (capDlog I' g' J' τ s x) ≤ p.M*p.η := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (zero_le_one.trans p.one_le) p.eta_nonneg)).mp
  have hh : d.reference.logSup ≤ ENNReal.ofReal (p.M*p.η) := le_add_self.trans d.bounded
  refine le_trans ?_ hh
  refine le_iSup_of_le s ?_
  exact le_iSup_of_le x le_rfl

local instance countableLeaf (L : M → Prop) : SecondCountableTopology (Subtype L) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem physical_k {s : J} (C : MetricCoordinates S (Leaf J t s)) {r : ℝ}
    (hsub : ball (0:X) r ⊆ C.source)
    (hc : ∀ x ∈ ball (0:X) r, ∀ v, p.G⁻¹ * ‖v‖ ^ 2 ≤
        C.form (inducedField S I (inclusion J t s) g) x v v ∧
        C.form (inducedField S I (inclusion J t s) g) x v v ≤ p.G * ‖v‖ ^ 2) :
    MemLp (d.sliceK s ∘ C.toFun) 4 (volume.restrict (ball (0:X) r)) ∧
      lpNorm (d.sliceK s ∘ C.toFun) 4 (volume.restrict (ball (0:X) r)) ≤ p.G^(3/8:ℝ)*p.κ := by
  let f := d.sliceK s
  let H := d.physical.slice_riemannian s
  let μ := volume.restrict (ball (0:X) r)
  have he : eLpNorm f 4 (volumeMeasure H) ≤ ENNReal.ofReal p.κ := by
    refine le_trans ?_ (show d.physical.kL4Sup ≤ _ from le_self_add.trans d.physical_bound)
    exact le_iSup_of_le s le_rfl
  have hh := TiltedK.chart_moment H C p.G_ge hsub hc (d.sliceK_continuous s).measurable
    (show (4:ℕ) ≠ 0 by decide)
  rw [TiltedK.enorm_moment (fun x => d.sliceK s (C.toFun x)) (by decide : (4:ℕ) ≠ 0)] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hm : MemLp (d.sliceK s ∘ C.toFun) 4 μ := by
    refine ⟨((d.sliceK_continuous s).comp_continuousOn
      (C.parametrization.continuousOn.mono hsub)).aestronglyMeasurable measurableSet_ball,?_⟩
    have hu := hh.trans (mul_le_mul_right (pow_le_pow_left' he 4) _)
    have hv : eLpNorm (d.sliceK s ∘ C.toFun) 4 μ ^ 4 < ⊤ := hu.trans_lt (by finiteness)
    by_contra! h
    rw [top_unique h,ENNReal.top_pow (by decide)] at hv
    exact lt_irrefl _ hv
  refine ⟨hm,?_⟩
  have hp := p.G_pos
  have hn := p.kappa_nonneg
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  have hk := TiltedK.chart_integral H C p.G_ge hsub hc (d.sliceK_continuous s).measurable
    (by decide : (4:ℕ) ≠ 0) hn (by norm_num only [Nat.cast_ofNat]; exact he)
  rw [TiltedK.fourth_power hm,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (3/8:ℝ)*↑(4:ℕ) = 3/2 by norm_num]
  exact hk

end MatchedData
end Curvature.Registration
