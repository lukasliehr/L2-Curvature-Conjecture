import Curvature.ClassicalLapse.InitialCharts.End
import Curvature.Harmonic.PositiveRadius.Charts.Center

/-!
# A finite core atlas with room to extend the charts

Each coordinate system is restricted on its target so that the
inverse and its differential stay unchanged on the smaller ball.
The compact cover is taken before selecting the common constant.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix)
open Extension.Classical (entries MemW MatArray)
open Green (Comparison)
open Sobolev (classicalGradient directional axis)
open Weighted (exterior Region vol derivative JetIndex)
local notation "I" => 𝓘(ℝ,X)
variable {D : MaximalData}
open Harmonic.LimitNotation
namespace InitialCharts

structure Patch (D : MaximalData) where
  outer : OpenPartialHomeomorph D.M X
  atlas : outer ∈ maximalAtlas I ∞ D.M
  buffer : closedBall (0:X) 2 ⊆ outer.target

namespace Patch

variable (P : Patch D)

def chart : OpenPartialHomeomorph D.M X :=
  (P.outer.symm.restrOpen (ball 0 2) isOpen_ball).symm

theorem chart_atlas : P.chart ∈ maximalAtlas I ∞ D.M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas P.atlas).mono fun _ hx => hx.1,
    (contMDiffOn_symm_of_mem_maximalAtlas P.atlas).mono fun _ hx => hx.1⟩

theorem target : P.chart.target = ball 0 2 :=
  inter_eq_right.mpr (ball_subset_closedBall.trans P.buffer)

def region := P.chart.source ∩ P.chart ⁻¹' (Weighted.ball 1 : Set X)

theorem isOpen : IsOpen P.region :=
  P.chart.continuousOn.isOpen_inter_preimage P.chart.open_source (Weighted.ball 1).isOpen

theorem extension : IsCompact (closure P.chart.source) ∧ closure P.chart.source ⊆ P.outer.source := by
  let K := P.outer.symm '' closedBall (0:X) 2
  have hc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (P.outer.continuousOn_symm.mono P.buffer)
  have he : closure P.chart.source ⊆ K := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    exact ⟨P.outer x,ball_subset_closedBall hx.2,P.outer.left_inv hx.1⟩
  exact ⟨hc.of_isClosed_subset isClosed_closure he,he.trans
    (image_subset_iff.mpr fun _ hy => P.outer.map_target (P.buffer hy))⟩

theorem comparable : ∃ c, Comparison D.g P.chart P.chart.source c := by
  obtain ⟨c,hc⟩ := Comparison.of_compact D.metric P.atlas P.extension.1 P.extension.2
  refine ⟨c,Subset.rfl,hc.one,fun _ hy v => ?_⟩
  exact hc.bound _ (image_mono (f := P.outer) subset_closure hy) v

theorem first (q : ℕ) :
    MemW (Weighted.ball 1) q 2 (classicalGradient (chartArray P.chart D.g)) :=
  core_mem ((first_smooth (D := D) P.chart_atlas).mono P.target.symm.le) q

theorem second (q : ℕ) :
    MemW (Weighted.ball 1) q 2 (chartArray P.chart D.k) :=
  core_mem ((second_smooth (D := D) P.chart_atlas).mono P.target.symm.le) q

theorem around (p : D.M) : ∃ P : Patch D, p ∈ P.region := by
  obtain ⟨χ,hχ,hp,h₀,_⟩ := Harmonic.PositiveRadius.centered_chart D.metric p
  have hm : (0:X) ∈ χ.target := h₀ ▸ χ.map_source hp
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp χ.open_target _ hm
  let s := r/3
  have hs : 0 < s := by unfold s; positivity
  have hu : closedBall (0:X) 2 ⊆ (rescaledChart χ hs).target := by
    rw [rescaledChart_target]
    intro x hx
    refine hb ?_
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hs.le).trans_lt
      (by unfold s; linarith)
  let P : Patch D := ⟨_,rescaledChart_atlas hs hχ,hu⟩
  have he : P.outer p = 0 := by
    change s⁻¹ • χ p = _
    rw [h₀,smul_zero]
  have h : p ∈ P.outer.source := (rescaledChart_source hs χ).symm.le hp
  have hm' : P.outer p ∈ ball (0:X) 2 := by rw [he]; exact mem_ball_self (by norm_num)
  exact ⟨P,⟨h,hm'⟩,show ‖P.outer p‖ < 1 from by rw [he,norm_zero]; norm_num⟩

theorem cover {K : Set D.M} (hK : IsCompact K) :
    ∃ (N : ℕ) (P : Fin N → Patch D), ∀ p ∈ K, ∃ i, p ∈ (P i).region := by
  classical
  choose Q hQ using fun p => around (D := D) p
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p => (Q p).region) (fun p => (Q p).isOpen)
    (fun p _ => mem_iUnion.mpr ⟨p,hQ p⟩)
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun i => Q (e.symm i).val,?_⟩
  intro p hp
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨e ⟨x,hx⟩,?_⟩
  simpa only [e.symm_apply_apply] using h

end Patch
end InitialCharts
end Curvature.ClassicalLapse
