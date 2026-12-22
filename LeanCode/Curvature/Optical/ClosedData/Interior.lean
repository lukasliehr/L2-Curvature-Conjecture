import Curvature.Optical.ClosedData.Values

/-!
# Restriction of the phase to the open interval

Definition `st:x3-098:closed-optical-data`. The time derivative of the
closed representative agrees with that of the given normal optical data
on the interior. Only the cap sign is needed in addition.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}
    {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)

theorem interior_mem (hq : includeInterior q ∈ d.Ω) : includeInterior q ∈ d.domain :=
  ⟨mem (Ioo_subset_Icc_self q.1.property),hq⟩

theorem TU_interior (hq : includeInterior q ∈ d.Ω) :
    d.TU (includeInterior q) = act d.ambient.T d.interior.U q := by
  let ξ := chartAt E q.2
  have hξ : ξ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas _
  have hx : q.2 ∈ ξ.source := mem_chart_source _ _
  have hb : q ∈ (box q.1 ξ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  let z := coords ξ (includeInterior q)
  have hn : cylinder a c E ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds q.1.property.1 q.1.property.2) univ_mem
  have hd := (d.dUIn_has hξ (d.interior_mem hq) hx).differentiableAt hn
  have he : d.interior.U =ᶠ[𝓝 q] (scalar ξ d.U) ∘ box q.1 ξ := by
    filter_upwards [(box q.1 ξ).open_source.mem_nhds hb] with r hr
    rw [d.agrees,Function.comp_apply,box_apply,scalar,ξ.left_inv hr.2]
    rfl
  rw [act_coord (box_atlas q.1 hξ) hb he hd,d.ambient.T_coordinates q.1 hξ,
    ← d.TUIn_eq hξ (d.interior_mem hq) hx,TUIn,dUIn,fderivWithin_of_mem_nhds hn,
    NormalFoliation.normal,map_smul,smul_eq_mul]
  rfl

theorem gradU_interior (q : times a c × M) :
    d.gradU (includeInterior q) = d.interior.gradU q := by
  unfold gradU Negative.gradU
  simp only [d.agrees,includeInterior]

theorem negative (hp : p ∈ d.domain) : d.TU p < 0 := by
  rcases hp.1.1.1.eq_or_lt with he|hl
  · exact d.cap p hp.2 (.inl he.symm)
  rcases hp.1.1.2.eq_or_lt with he|hr
  · exact d.cap p hp.2 (.inr he)
  let q : times a c × M := (⟨p.1,hl,hr⟩,p.2)
  exact (d.TU_interior (q := q) hp.2).trans_lt (d.interior.negative q hp.2)

theorem TUIn_negative (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : d.TUIn χ (coords χ p) < 0 := by
  rw [d.TUIn_eq hχ hp hx]
  exact d.negative hp

theorem b_pos (hp : p ∈ d.domain) : 0 < d.b p :=
  neg_pos.mpr (inv_neg''.mpr (d.negative hp))

theorem V_interior (hq : includeInterior q ∈ d.Ω) :
    d.V (includeInterior q) = d.interior.V q := by
  rw [d.interior.V_eq hq,V,b,d.TU_interior hq,d.interior.b_eq,d.gradU_interior]
  rfl

end Curvature.Optical.ClosedData
