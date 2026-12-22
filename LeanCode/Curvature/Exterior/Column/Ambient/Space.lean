import Curvature.Exterior.Column.Ambient.Metric

/-!
# Open temporal space for a column

For `st:fd094-1:comparison` the real clock ranges over all of ℝ
before the time cut. Translation in the first component flattens
a level while preserving each of its Cartesian spatial labels.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacetime)
open Einstein.BottomConstraints (NormalExtension inclusion_derivative)
open Temporal (Leaf inclusion FlatChart)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)

attribute [local instance] charts leafManifold

theorem point_smooth (t : ℝ) : ContDiff ℝ ∞ (point t) :=
  spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem point_immersion (t : ℝ) (x : SpatialVector) :
    Function.Injective (mfderiv S₃ D₄ (point t) x) := by
  rw [mfderiv_eq_fderiv,(inclusion_derivative t x).fderiv]
  exact Einstein.CanonicalData.slice_injective

theorem inclusion_smooth (s : times) : ContMDiff S₃ D₄ ∞ (inclusion times clock s) := by
  rw [inclusion_eq]
  exact (point_smooth _).contMDiff.comp (identify s).symm.contMDiff

theorem immersion (s : times) (x : Leaf times clock s) :
    Function.Injective (mfderiv S₃ D₄ (inclusion times clock s) x) := by
  rw [inclusion_eq,mfderiv_comp _ ((point_smooth _).contMDiff.mdifferentiable (by simp) _)
    ((identify s).symm.mdifferentiable (by simp) _)]
  exact (point_immersion _ _).comp
    ((identify s).symm.mfderivToContinuousLinearEquiv (by simp) x).injective

private theorem no_end (r : ℝ) : r ∉ times.ends := by
  rw [times.ends_iff]
  rintro (hl|hu)
  · have := hl.2 (show r-1 ∈ times.carrier from mem_univ _)
    linarith
  · have := hu.2 (show r+1 ∈ times.carrier from mem_univ _)
    linarith

private def centered (p : X) : X ≃ₜ Temporal.Model :=
  spacetime.symm.toHomeomorph.trans (Homeomorph.subRight (p 0,(0:SpatialVector)))

def flat (p : X) : FlatChart D₄ times clock p where
  e := (centered p).toEquiv.toPartialEquiv
  mem := mem_univ _
  open_source := isOpen_univ
  continuous := (centered p).continuous.continuousOn
  continuous_inv := (centered p).symm.continuous.continuousOn
  W := univ
  isOpen := isOpen_univ
  target := by
    ext z
    exact ⟨fun _ => ⟨mem_univ _,fun h => (no_end _ h).elim⟩,fun _ => mem_univ _⟩
  center := sub_self _
  level := fun q _ => (sub_eq_zero (a := q 0) (b := p 0)).symm
  forward := by
    intro q _ a _
    refine ⟨centered p,univ,isOpen_univ,mem_univ _,
      (spacetime.symm.contDiff.sub contDiff_const).contDiffOn,fun z _ _ => ⟨mem_univ _,?_⟩⟩
    rw [extChartAt_model_space_eq_id]
    rfl
  inverse := by
    intro q _ a _
    refine ⟨(centered p).symm,univ,isOpen_univ,mem_univ _,
      (spacetime.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn,?_⟩
    intro y _ _
    rw [extChartAt_model_space_eq_id]
    exact ⟨mem_univ _,rfl⟩

theorem flatten (s : times) (p : Leaf times clock s) :
    ∃ (e : FlatChart D₄ times clock p.val)
      (χ : OpenPartialHomeomorph (Leaf times clock s) SpatialVector),
      χ ∈ maximalAtlas S₃ ∞ (Leaf times clock s) ∧
      χ.source = (inclusion times clock s) ⁻¹' e.e.source ∧
      ∀ q ∈ χ.source, e.e q.val = (0,χ q) := by
  refine ⟨flat p.val,chartAt SpatialVector p,chart_mem_maximalAtlas p,rfl,?_⟩
  intro q _
  exact Prod.ext (sub_eq_zero.mpr (q.property.trans p.property.symm)) (sub_zero _)

theorem space {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) : Temporal.Space D₄ (ambientMetric A) times clock := by
  refine ⟨⟨by simp [X,Sobolev.Domain],by simp,lorentzian A ha,
    clock_smooth.of_le (by simp),timelike A ha,fun _ => mem_univ _,?_,?_,
    fun _ => Topology.IsEmbedding.subtypeVal,inclusion_smooth,immersion⟩,?_,
    chartExtensions_of_smooth contMDiff_id,flatten⟩
  · intro p
    exact iff_of_true BoundarylessManifold.isInteriorPoint (by simp [times])
  · intro s
    ext z
    exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩
  · exact Set.ext fun s => ⟨fun _ => mem_univ _,fun _ => ⟨point s 0,rfl⟩⟩

end Curvature.Exterior.Column
