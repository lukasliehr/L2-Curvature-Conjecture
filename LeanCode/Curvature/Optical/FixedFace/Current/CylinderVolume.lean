import Curvature.Measure.ProductDivergence
import Curvature.Optical.Cylinder.Graph
import Curvature.Optical.FixedFace.Current.CylinderFrame

/-!
# The volume and the caps of the cylinder

For `st:fd109-1:cylinder-energy`. The coordinate volume of `h = n²dt²+γ` is `n dt dA_t`, its two
outward unit normals are `L` at the upper cap and `-L` at the lower one, and the induced areas are
`dA_t`. The divergence theorem of the product therefore applies on the cylinder.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)
open Chart (rootDet metricVolume)
open ProductDivergence (planar induced faceArea flux IsUnitNormal UpperNormal LowerNormal)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

theorem generator_normal (z : Base) : IsUnitNormal (d := 2) (A.h z) (A.generator z) := by
  have hn := (A.n_pos z).ne'
  refine ⟨?_,fun w => ?_⟩
  · rw [A.h_apply]
    simp only [generator,map_zero,add_zero]
    field_simp
  · rw [A.h_apply]
    simp [generator]

theorem upper_generator (c : ℝ) :
    UpperNormal (d := 2) A.h c fun y => A.generator (c,y) := fun _ =>
  ⟨A.generator_normal _,inv_pos.mpr (A.n_pos _)⟩

theorem lower_generator (c : ℝ) :
    LowerNormal (d := 2) A.h c fun y => -A.generator (c,y) := fun _ =>
  ⟨(A.generator_normal _).neg,neg_neg_of_pos (inv_pos.mpr (A.n_pos _))⟩

theorem root_induced (z : Base) : rootDet (planar 2) (induced (A.h z)) = A.J z := by
  rw [rootDet,J]
  congr 2
  ext i j
  rw [Chart.gram_apply,Chart.gram_apply,ProductDivergence.induced_apply,A.h_apply,
    ProductDivergence.planar_apply,ProductDivergence.planar_apply]
  simp [Sharp.Frame.basis,Sobolev.axis]

/-- The coordinate density of the cylinder metric is `nJ`. -/
theorem root_full (z : Base) : rootDet (ProductDivergence.full 2) (A.h z) = A.J z * A.n z := by
  have hs (v w : Base) : A.h z v w = A.h z w v := by
    rw [A.h_apply,A.h_apply,A.γ_symm]
    ring
  have h := (A.generator_normal z).flux_upper hs (inv_pos.mpr (A.n_pos z)) (A.generator z)
  rw [(A.generator_normal z).unit,one_mul,A.root_induced] at h
  rw [h,generator]
  field_simp [(A.n_pos z).ne']

theorem cylinder_area (c : ℝ) : faceArea (d := 2) A.h c = A.area c :=
  congrArg (Measure.withDensity volume) (funext fun y =>
    congrArg ENNReal.ofReal (A.root_induced (c,y)))

/-- The coordinate volume of the cylinder metric is `dV = n dt dA_t`. -/
theorem cylinder_volume : metricVolume (ProductDivergence.full 2) A.h D = A.dV := by
  have hm : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  have hJ : AEMeasurable (fun z => ENNReal.ofReal (A.J z)) (volume.restrict D) :=
    (A.J_smooth.continuousOn.aemeasurable hm).ennreal_ofReal
  have hn : AEMeasurable (fun z => ENNReal.ofReal (A.n z)) (volume.restrict D) :=
    (A.n_smooth.continuousOn.aemeasurable hm).ennreal_ofReal
  rw [metricVolume,dV,bulk,← withDensity_mul₀ hJ hn]
  refine congrArg _ (funext fun z => ?_)
  rw [A.root_full]
  exact ENNReal.ofReal_mul (show 0 ≤ A.J z from Real.sqrt_nonneg _)

theorem cylinder_flux (c : ℝ) (Y : Base → Base) (ν : X → Base) :
    flux (d := 2) A.h Y c ν = ∫ y, A.h (c,y) (Y (c,y)) (ν y) ∂A.area c := by
  rw [flux,A.cylinder_area]

/-- The divergence theorem on the cylinder. The caps have the outward normals `L` and `-L`. -/
theorem divergence_cylinder {Y : Base → Base} {K : Set Base} (hY : ContDiffOn ℝ 1 Y D)
    (hK : IsCompact K) (hz : ∀ z ∈ D, z ∉ K → Y z = 0) :
    Integrable (Chart.divergenceWithin A.h D Y) A.dV ∧
      ∫ z, Chart.divergenceWithin A.h D Y z ∂A.dV =
        ∫ y, A.h (s,y) (Y (s,y)) (A.generator (s,y)) ∂A.area s -
          ∫ y, A.h (0,y) (Y (0,y)) (A.generator (0,y)) ∂A.area 0 := by
  have h := ProductDivergence.divergence_interval (d := 2) A.time.1 A.faceFrame.metric hY hK hz
    (A.upper_generator s) (A.lower_generator 0)
  rw [A.cylinder_flux,A.cylinder_flux] at h
  have hD : ProductDivergence.domain 2 (Icc 0 s) = D := rfl
  rw [hD,A.cylinder_volume] at h
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [map_neg,integral_neg]
  rfl

end Curvature.Optical.Cylinder.Data
