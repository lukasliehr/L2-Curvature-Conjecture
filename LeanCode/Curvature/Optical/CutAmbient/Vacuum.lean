import Curvature.Optical.ClosedData.Metric
import Curvature.Geometry.LapseEquation

/-!
# Vacuum on a closed optical slab in any smooth metric representative

For `st:ff098-1:ambient`, Ricci is zero on the interior part of the
product chart, hence also at either included time face. The metric need
not satisfy the vacuum equation outside the original slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {W : Set (ℝ × E)}
    {g : ℝ × E → Form (ℝ × E)}

local notation "S" => 𝓘(ℝ,E)

theorem metricIn_box (t : times a c) (hχ : χ ∈ maximalAtlas S ∞ M) :
    EqOn (d.metricIn χ) (coefficients (box t χ) d.ambient.metric) (Ioo a c ×ˢ χ.target) := by
  intro z hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [metricIn_apply,d.ambient.box_formula t hχ ((box_target t χ).symm.subset hz)]

/-- In particular the representative need not be block diagonal off the slab. -/
theorem ricci_eq_zero (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) (ho : IsOpen W) (hm : coords χ p ∈ W)
    (hg : IsMetricOn g W) (he : EqOn g (d.metricIn χ) (cylinder a c E ∩ W)) :
    ricci g (coords χ p) = 0 := by
  let D := (Ioo a c ×ˢ χ.target) ∩ W
  have hd : IsOpen D := (isOpen_Ioo.prod χ.open_target).inter ho
  have hc : coords χ p ∈ closure D := by
    refine ho.closure_inter ⟨?_,hm⟩
    rw [closure_prod_eq,closure_Ioo d.lt.ne]
    exact ⟨hp.1,subset_closure (χ.map_source hx)⟩
  apply ((hg.smooth_ricci.continuousOn _ hm).mono (show D ⊆ W from inter_subset_right)
    ).eq_const_of_mem_closure hc
  intro z hz
  let t : times a c := ⟨z.1,hz.1.1⟩
  let G := coefficients (box t χ) d.ambient.metric
  have hG : IsMetricOn G (Ioo a c ×ˢ χ.target) := (d.ambient.block t hχ).ambient
  have h₀ : ricci G z = 0 := by
    obtain ⟨q,hq,hqz⟩ := (box t χ).surjOn ((box_target t χ).symm.subset hz.1)
    rw [← hqz]
    exact d.ambient.vacuum_inChart t hχ hq (d.interior.vacuum q)
  have he' : EqOn g G D := by
    intro w hw
    exact (he ⟨mem (Ioo_subset_Icc_self hw.1.1),hw.2⟩).trans (d.metricIn_box t hχ hw.1)
  have hΓ := hg.christoffel_eqOn hG hd.uniqueDiffOn inter_subset_right inter_subset_left he'
  have hv := hΓ.eventuallyEq_of_mem (hd.mem_nhds hz)
  have hR : curvatureOp (christoffel g) z = curvatureOp (christoffel G) z := by
    rw [curvatureOp,curvatureOp,hv.fderiv_eq,hΓ hz]
  rw [← h₀,ricci,ricci,ricciEnd,ricciEnd,hR]

end Curvature.Optical.ClosedData
