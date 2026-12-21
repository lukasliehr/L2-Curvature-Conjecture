import Curvature.Geometry.Temporal.Orientation.Cone
import Curvature.Geometry.Temporal.Orientation.Regularity
import Curvature.DivCurl.Vacuum.Basic

/-!
# Time orientation of a C¹ temporal clock

In `st:classical-assembly:setting`, a smooth timelike reference near a
given point is obtained by keeping the chart components of the normal
at that point constant. The timelike and clock positivity inequalities
persist on an open neighbourhood by continuity.
-/

open Filter Set Manifold Bundle
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)

include h

theorem normal_dt_pos (p : M) : 0 < mvfderiv I t p (normal I g t p) :=
  (h.clock_cone_iff_dt_pos _).mp (Curvature.normal_future (h.timelike p)).2

theorem local_timelike_reference (p : M) :
    ∃ (U : Set M) (S : ∀ z, TangentSpace I z),
      IsOpen U ∧ p ∈ U ∧ S p = normal I g t p ∧
      ContMDiffOn I I.tangent ∞ (fun z => TotalSpace.mk' E z (S z)) U ∧
      ∀ z ∈ U, Timelike g (S z) ∧ 0 < mvfderiv I t z (S z) := by
  let v := chartD I p p (normal I g t p)
  let S := fun z => (chartD I p z).inverse v
  let O := (extChartAt I p).source
  let W := O ∩ (fun z => g z (S z) (S z)) ⁻¹' Iio 0
  let U := W ∩ (fun z => mvfderiv I t z (S z)) ⁻¹' Ioi 0
  have hp : p ∈ O := mem_extChartAt_source p
  have he : S p = normal I g t p := (chartD_invertible I hp).inverse_apply_self _
  have hw : IsOpen W := (h.constant_field_square p v).isOpen_inter_preimage
    (isOpen_extChartAt_source _) isOpen_Iio
  have hu : IsOpen U := ((h.constant_field_dt p v).mono
    (show W ⊆ O from inter_subset_left)).isOpen_inter_preimage hw isOpen_Ioi
  have ht : g p (S p) (S p) < 0 := by rw [he,h.unit]; exact neg_one_lt_zero
  have hd : 0 < mvfderiv I t p (S p) := by rw [he]; exact h.normal_dt_pos p
  exact ⟨U,S,hu,⟨⟨hp,ht⟩,hd⟩,he,(constant_field_smooth p v).mono
    (fun _ hz => hz.1.1),fun _ hz => ⟨hz.1.2,hz.2⟩⟩

/-- The clock-defined timelike cone as a time orientation with smooth
local reference fields, even when the clock is only C¹. -/
def orientation : DivCurl.TimeOrientation I g where
  future p v := Timelike g v ∧ g p (-gradient I g t p) v < 0
  local_reference p := by
    obtain ⟨U,S,ho,hp,_,hc,hs⟩ := h.local_timelike_reference p
    refine ⟨U,S,ho,hp,hc,fun z hz => ?_⟩
    exact ⟨(hs z hz).1,h.clock_cone_iff_reference (hs z hz).1 (hs z hz).2⟩

theorem future_iff_dt_pos (p : M) (v : TangentSpace I p) :
    h.orientation.future p v ↔ Timelike g v ∧ 0 < mvfderiv I t p v := by
  rw [← h.clock_cone_iff_dt_pos]
  rfl

theorem normal_future (p : M) : h.orientation.future p (normal I g t p) :=
  Curvature.normal_future (h.timelike p)

theorem negative_gradient_future (p : M) : h.orientation.future p (-gradient I g t p) := by
  have ht : g p (-gradient I g t p) (-gradient I g t p) < 0 := by
    rw [map_neg (g p),neg_apply,map_neg,neg_neg]
    exact h.timelike p
  exact ⟨ht,ht⟩

end Curvature.Coarea.TemporalSlab
