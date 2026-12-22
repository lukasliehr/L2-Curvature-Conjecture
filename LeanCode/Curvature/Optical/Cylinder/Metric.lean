import Curvature.Optical.Cylinder.Frame
import Curvature.Optical.Transported.Along
import Curvature.Optical.ClosedData.Extensions

/-!
# Metricity of the spatial connection on the cylinder

Use one ambient metric representative at the evaluation point.
The pairing identity only uses derivatives within the parameter
slab and is valid at both caps.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Chart (christoffel)
open Transported

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {z : Base} {F G : A.Section}

local notation "D" => domain s
local notation "R" => A.metric.toSmoothMetric.representative

set_option backward.isDefEq.respectTransparency false

def patch (a : M) := extChartAt I a ∘ A.Φ
def components (a : M) (Y : A.Section) (y : Base) := chartD I a (A.Φ y) (Y y)

theorem along (hz : z ∈ D) :
    Along.At D univ (A.patch (A.Φ z)) (R (A.Φ z)) (christoffel (R (A.Φ z))) z := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have he := (A.extension z hz _ hU.source).regular hz
  have hm := hU.metric.isOpen.mem_nhds hU.mem
  refine ⟨ClosedData.unique A.time.1,uniqueDiffOn_univ,hz,?_,mapsTo_univ _ _,he,
    ((hU.metric.smooth.contDiffAt hm).differentiableAt (by simp)).differentiableWithinAt,
    ?_,hU.metric.invertible _ hU.mem,?_⟩
  · rw [domain,ClosedData.cylinder,interior_prod_eq,closure_prod_eq,
      closure_interior_Icc A.time.1.ne,interior_univ,closure_univ]
    exact hz
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with y hy using hU.metric.symm y hy
  · intro v w
    rw [fderivWithin_univ]
    rfl

theorem patch_deriv (hz : z ∈ D) {a : M} (ha : A.Φ z ∈ (extChartAt I a).source) (X : Base) :
    Along.tangent D (A.patch a) X z = chartD I a (A.Φ z) (A.push z X) := by
  have hu : UniqueDiffWithinAt ℝ D z := ClosedData.unique A.time.1 _ hz
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (A.Φ z) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hd := mfderiv_comp_mfderivWithin z hc
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hd
  exact DFunLike.congr_fun hd X

theorem patch_pair (hz : z ∈ D) :
    ∀ᶠ y in 𝓝[D] z, ∀ v w : TangentSpace I (A.Φ y),
      R (A.Φ z) (A.patch (A.Φ z) y) (chartD I (A.Φ z) (A.Φ y) v)
        (chartD I (A.Φ z) (A.Φ y) w) = g (A.Φ y) v w := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have he := (A.extension z hz _ hU.source).regular hz
  have hs : ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I (A.Φ z)).source :=
    (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds (I := I) _)
  filter_upwards [hs,he.continuousWithinAt.eventually (hU.metric.isOpen.mem_nhds hU.mem)]
    with y hy hu
  intro v w
  rw [hU.agrees (show A.patch (A.Φ z) y ∈ _ from ⟨(extChartAt I _).map_source hy,hu⟩)]
  exact chartMetric_map I g hy v w

def ambient (F : A.Section) (z X : Base) :=
  Along.cov D (A.patch (A.Φ z)) (christoffel (R (A.Φ z))) X (A.components (A.Φ z) F) z

theorem nablaE_eq (hz : z ∈ D) (F : A.Section) (X : Base) :
    A.nablaE F z X = A.project (A.Φ z)
      ((chartD I (A.Φ z) (A.Φ z)).inverse (A.ambient F z X)) := by
  rw [ambient,Along.cov,A.patch_deriv hz (mem_extChartAt_source _)]
  rfl

theorem nablaE_spatial (F : A.Section) (z X : Base) :
    g (A.Φ z) (A.T (A.Φ z)) (A.nablaE F z X) = 0 := A.project_spatial _ _

theorem nablaE_pair (hz : z ∈ D) (F : A.Section) (hG : A.IsSpatial G) (X : Base) :
    g (A.Φ z) (A.nablaE F z X) (G z) =
      R (A.Φ z) (A.patch (A.Φ z) z) (A.ambient F z X) (A.components (A.Φ z) G z) := by
  have hi := chartD_invertible I (mem_extChartAt_source (A.Φ z))
  rw [A.nablaE_eq hz,project,map_add,add_apply,map_smul,smul_apply,hG z hz,smul_zero,add_zero,
    ← (A.patch_pair hz).self_of_nhdsWithin hz,hi.self_apply_inverse]
  rfl

/-- Differentiability in the ambient chart at the given point is
enough. Only the values of the sections on the slab enter. -/
theorem metricity (hz : z ∈ D) (hF : A.IsSpatial F) (hG : A.IsSpatial G)
    (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    (hg : DifferentiableWithinAt ℝ (A.components (A.Φ z) G) D z) (X : Base) :
    fderivWithin ℝ (fun y => g (A.Φ y) (F y) (G y)) D z X =
      g (A.Φ z) (A.nablaE F z X) (G z) + g (A.Φ z) (F z) (A.nablaE G z X) := by
  have he : (fun y => g (A.Φ y) (F y) (G y)) =ᶠ[𝓝[D] z] fun y =>
      R (A.Φ z) (A.patch (A.Φ z) y) (A.components (A.Φ z) F y)
        (A.components (A.Φ z) G y) := by
    filter_upwards [A.patch_pair hz] with y hy using (hy _ _).symm
  rw [he.fderivWithin_eq_of_mem hz,(A.along hz).pairing X hf hg,
    A.nablaE_pair hz F hG,A.metric.symm (A.Φ z) (F z),A.nablaE_pair hz G hF,
    (A.along hz).symm (A.components (A.Φ z) F z)]
  rfl

end Curvature.Optical.Cylinder.Data
