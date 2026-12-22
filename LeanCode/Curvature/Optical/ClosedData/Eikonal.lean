import Curvature.Optical.ClosedData.Regular
import Curvature.Optical.ClosedData.Metric

/-!
# Extension of the eikonal equality to both caps

The relative domain may vary in space and time. At each of its points
use only the open interval along the fixed spatial label and the local
continuity of the first chart jet. This proves the optical equality of
`st:x3-098:closed-optical-data` without an extra boundary assumption.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

theorem spatialIn_pair (hχ : χ ∈ maximalAtlas S ∞ M) (hx : p.2 ∈ χ.source)
    (u v : TangentSpace S p.2) :
    d.ambient.spatialIn χ (coords χ p) (mfderiv S S χ p.2 u) (mfderiv S S χ p.2 v) =
      d.ambient.h p.1 p.2 u v := by
  change d.ambient.spatialIn χ (coords χ p) (differential hχ hx u) (differential hχ hx v) = _
  rw [Data.spatialIn,coords,coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem length_in (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    √(d.ambient.spatialIn χ (coords χ p) (d.gradientIn χ (coords χ p))
      (d.gradientIn χ (coords χ p))) = -d.TUIn χ (coords χ p) := by
  let D := Ioo a c ∩ (fun t => (t,p.2)) ⁻¹' d.Ω
  have hc : p.1 ∈ closure D := by
    refine (d.isOpen.preimage (continuous_id.prodMk continuous_const)).closure_inter ⟨?_,hp.2⟩
    rw [closure_Ioo d.lt.ne]
    exact hp.1.1
  let f := fun z => √(d.ambient.spatialIn χ z (d.gradientIn χ z) (d.gradientIn χ z)) +
    d.TUIn χ z
  have hz : coords χ p ∈ cylinder a c E := mem hp.1.1
  have hh := ((d.spatial_ext χ hχ p hp.1 hx).regular hz).continuousWithinAt
  have hu := ((d.gradientIn_ext hχ hp hx).regular hz).continuousWithinAt
  have ht := ((d.TUIn_ext hχ hp hx).regular hz).continuousWithinAt
  have hf : ContinuousWithinAt f (cylinder a c E) (coords χ p) :=
    ((hh.clm_apply hu).clm_apply hu).sqrt.add ht
  have hw : ContinuousWithinAt (fun t => f (coords χ (t,p.2))) D p.1 :=
    hf.comp (f := fun t => (t,χ p.2)) (continuousWithinAt_id.prodMk continuousWithinAt_const)
      (fun _ hr => mem (Ioo_subset_Icc_self hr.1))
  apply eq_neg_of_add_eq_zero_left
  apply hw.eq_const_of_mem_closure hc
  intro t h
  let q : times a c × M := (⟨t,h.1⟩,p.2)
  have ho : includeInterior q ∈ d.Ω := h.2
  have hm := d.interior_mem ho
  change f (coords χ (includeInterior q)) = 0
  unfold f
  rw [d.gradientIn_eq hχ hm hx,d.spatialIn_pair (p := includeInterior q) hχ hx,
    d.TUIn_eq hχ hm hx,d.TU_interior ho,d.gradU_interior]
  exact add_eq_zero_iff_eq_neg.mpr (d.interior.length ho)

theorem length (hp : p ∈ d.domain) :
    √(d.ambient.h p.1 p.2 (d.gradU p) (d.gradU p)) = -d.TU p := by
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  have hx := mem_chart_source E p.2
  have h := d.length_in hχ hp hx
  rw [d.gradientIn_eq hχ hp hx,d.spatialIn_pair hχ hx,d.TUIn_eq hχ hp hx] at h
  exact h

theorem length_pos (hp : p ∈ d.domain) :
    0 < √(d.ambient.h p.1 p.2 (d.gradU p) (d.gradU p)) := by
  rw [d.length hp]
  exact neg_pos.mpr (d.negative hp)

theorem eikonal (hp : p ∈ d.domain) :
    d.ambient.h p.1 p.2 (d.gradU p) (d.gradU p) = (d.TU p)^2 := by
  have h := congrArg (fun r : ℝ => r^2) (d.length hp)
  simpa only [Real.sq_sqrt (Real.sqrt_pos.mp (d.length_pos hp)).le,neg_sq] using h

theorem V_unit (hp : p ∈ d.domain) :
    d.ambient.h p.1 p.2 (d.V p).2 (d.V p).2 = 1 := by
  change d.ambient.h p.1 p.2 (d.b p • d.gradU p) (d.b p • d.gradU p) = _
  rw [map_smul (d.ambient.h p.1 p.2),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,d.eikonal hp,b]
  have hn := (d.negative hp).ne
  field_simp

theorem VIn_unit (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    d.ambient.spatialIn χ (coords χ p) (d.VIn χ (coords χ p)) (d.VIn χ (coords χ p)) = 1 := by
  rw [d.VIn_eq hχ hp hx,d.spatialIn_pair hχ hx,d.V_unit hp]

end Curvature.Optical.ClosedData
