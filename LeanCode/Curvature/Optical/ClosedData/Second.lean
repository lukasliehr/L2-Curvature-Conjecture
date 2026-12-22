import Curvature.Optical.ClosedData.Connection

/-!
# Chart independence of the second form at the caps

Agreement follows on the open time interval from the spatial second
form of the normal product. At the two end times continuity along the
fixed spatial label suffices.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {x : M} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

def k (p : ℝ × M) : LinearMap.BilinForm ℝ (TangentSpace S p.2) :=
  let χ := chartAt E p.2
  let L := (mfderiv S S χ p.2).toLinearMap
  (d.kIn χ (coords χ p)).toBilinForm.compl₁₂ L L

theorem kIn_spatial (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source)
    {t : ℝ} (ht : t ∈ Ioo a c) (u v : TangentSpace S x) :
    d.kIn χ (t,χ x) (mfderiv S S χ x u) (mfderiv S S χ x v) =
      d.ambient.second t x u v := by
  change d.kIn χ (t,χ x) (differential hχ hx u) (differential hχ hx v) = _
  rw [d.kIn_interior hχ ⟨ht,χ.map_source hx⟩,coefficients_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem k_interior (hp : p.1 ∈ Ioo a c) (u v : TangentSpace S p.2) :
    d.k p u v = d.ambient.second p.1 p.2 u v :=
  d.kIn_spatial (chart_mem_maximalAtlas p.2) (mem_chart_source _ _) hp u v

private theorem kIn_continuous (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) (u v : E) :
    ContinuousWithinAt (fun t => d.kIn χ (t,χ p.2) u v) (Ioo a c) p.1 := by
  have hh := ((d.kIn_ext hχ hp hx).regular (mem hp.1)).continuousWithinAt
  have he : ContinuousWithinAt (fun t => d.kIn χ (t,χ p.2)) (Ioo a c) p.1 :=
    hh.comp (f := fun t => (t,χ p.2)) (continuousWithinAt_id.prodMk continuousWithinAt_const)
      (fun _ ht => mem (Ioo_subset_Icc_self ht))
  exact (he.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const

theorem k_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) (u v : TangentSpace S p.2) :
    d.k p u v = d.kIn χ (coords χ p) (differential hχ hx u) (differential hχ hx v) := by
  let ρ := chartAt E p.2
  let D := mfderiv S S ρ p.2
  have h₁ := d.kIn_continuous (chart_mem_maximalAtlas p.2) hp
    (mem_chart_source E p.2) (D u) (D v)
  have h₂ := d.kIn_continuous hχ hp hx (differential hχ hx u) (differential hχ hx v)
  have hc : p.1 ∈ closure (Ioo a c) := by rw [closure_Ioo d.lt.ne]; exact hp.1
  apply sub_eq_zero.mp
  apply (h₁.sub h₂).eq_const_of_mem_closure hc
  intro t ht
  exact sub_eq_zero.mpr ((d.kIn_spatial (chart_mem_maximalAtlas p.2)
    (mem_chart_source _ _) ht u v).trans (d.kIn_spatial hχ hx ht u v).symm)

end Curvature.Optical.ClosedData
