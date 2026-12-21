import Curvature.Geometry.FoliatedMetric.Signature
import Curvature.DivCurl.Vacuum.Basic

/-!
# Smooth fields and time orientation in zero shift

`st:geometry:normal-foliation`. In any product chart the time field has
constant components. The same timelike reference field defines all the
future cones, and the lapse-normalized vector is a smooth future unit field.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation

open Atlas

set_option backward.isDefEq.respectTransparency false in
private theorem section_smooth {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace V P] [IsManifold 𝓘(ℝ,V) ∞ P]
    {Y : ∀ p : P, TangentSpace 𝓘(ℝ,V) p}
    (h : ∀ p, ContDiffOn ℝ ∞ (vectorCoords (chartAt V p) Y) (chartAt V p).target) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V).tangent ∞ (T% Y) := by
  intro p
  rw [contMDiffAt_section]
  let e := trivializationAt V (TangentSpace 𝓘(ℝ,V)) p
  have hp := mem_chart_source V p
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) p
  have hv := (h p).contDiffAt ((chartAt V p).open_target.mem_nhds ((chartAt V p).map_source hp))
  apply (hv.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hχ hp)).congr_of_eventuallyEq
  filter_upwards [(chartAt V p).open_source.eventually_mem hp] with x hx
  have he : x ∈ e.baseSet := by simpa [e] using hx
  change (e (TotalSpace.mk' V x (Y x))).2 = vectorCoords (chartAt V p) Y (chartAt V p x)
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he, vectorCoords_apply hχ hx]
  unfold e
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl

namespace Data

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {I : Opens ℝ}
    [IsManifold 𝓘(ℝ,E) ∞ M] (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

omit [FiniteDimensional ℝ E] in
theorem time_coordinates (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) :
    differential (box_atlas t hχ) hq (timeField E q) = time E := by
  rw [box_deriv t hχ]
  exact Prod.ext rfl (map_zero _)

theorem T_coordinates (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) :
    differential (box_atlas t hχ) hq (d.T q) = normal (d.lapseIn χ) (box t χ q) := by
  rw [T,map_smul,time_coordinates t hχ hq,normal,box_apply]
  simp only [lapseIn,lapseValue,χ.left_inv hq.2]

theorem T_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    EqOn (vectorCoords (box t χ) d.T) (normal (d.lapseIn χ)) (box t χ).target := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (box t χ).surjOn hz
  exact (vectorCoords_apply (box_atlas t hχ) hq _).trans (d.T_coordinates t hχ hq)

omit [FiniteDimensional ℝ E] in
theorem time_smooth : ContMDiff A (A).tangent ∞ (T% (timeField E (M := M) (I := I))) := by
  apply section_smooth
  intro q
  rw [← box_preferred q]
  refine (contDiffOn_const (c := time E)).congr ?_
  intro z hz
  obtain ⟨p,hp,rfl⟩ := (box q.1 (chartAt E q.2)).surjOn hz
  have hχ := chart_mem_maximalAtlas («I» := S) (n := ∞) q.2
  exact (vectorCoords_apply (box_atlas q.1 hχ) hp _).trans (time_coordinates q.1 hχ hp)

theorem T_smooth : ContMDiff A (A).tangent ∞ (T% d.T) := by
  apply section_smooth
  intro q
  rw [← box_preferred q]
  have hχ := chart_mem_maximalAtlas («I» := S) (n := ∞) q.2
  apply ContDiffOn.congr _ (d.T_inChart q.1 hχ)
  rw [box_target]
  exact (d.block q.1 hχ).normal_smooth

def orientation : DivCurl.TimeOrientation A d.metric where
  future q v := Timelike d.metric v ∧ d.metric q v (timeField E q) < 0
  local_reference q := by
    refine ⟨univ, timeField E,isOpen_univ,mem_univ _,time_smooth.contMDiffOn,fun x _ => ?_⟩
    refine ⟨?_,fun _ => Iff.rfl⟩
    unfold Timelike
    rw [d.time_time]
    exact neg_neg_of_pos (sq_pos_of_pos (d.lapse_pos x))

theorem future (q : I × M) : d.orientation.future q (d.T q) :=
  ⟨(d.unit q).trans_lt (by norm_num),(d.normal_time q).trans_lt (neg_neg_of_pos (d.lapse_pos q))⟩

end Data
end Curvature.NormalFoliation
