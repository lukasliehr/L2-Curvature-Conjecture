import Curvature.Registration.Crossing.Containment.Basic

/-!
# Limits of a continuous inverse branch at a closed cut

For `sc:registration:crossing-cap`, the common part of an inverse
chart with the graph domain is convex after restriction to a small
ball. A lift in the chart agrees there with the original branch.
This gives a full relative limit even at a rim label.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
open Harmonic (X)
open Temporal (Leaf Model ClockChart)

variable {R₀ Cb b T : ℝ} {M : Type*} [TopologicalSpace M]

theorem convex_graph (R₀ Cb b T : ℝ) :
    Convex ℝ (graphDomain b T (radius R₀ Cb T)) := by
  intro u hu v hv c d hc hd he
  refine ⟨convex_Ioc _ _ hu.1 hv.1 hc hd he,?_⟩
  have hh : c * ‖u.2‖ + d * ‖v.2‖ < c * radius R₀ Cb T u.1 + d * radius R₀ Cb T v.1 := by
    rcases hc.eq_or_lt with h|h
    · have h' : d = 1 := by linarith
      simpa only [← h,h',zero_mul,zero_add,one_mul] using hv.2
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2 h)
      (mul_le_mul_of_nonneg_left hv.2.le hd)
  change ‖c • u.2 + d • v.2‖ < radius R₀ Cb T (c*u.1+d*v.1)
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hc,Real.norm_of_nonneg hd]
  refine hh.trans_eq ?_
  unfold radius
  linear_combination (R₀-Cb*T) * he

theorem continuous_of_dense_limits {D S : Set Model} {ψ ψ' : Model → M} [RegularSpace M]
    (hd : S ⊆ closure D) (hl : ∀ z ∈ S, Tendsto ψ (𝓝[D] z) (𝓝 (ψ' z))) :
    ContinuousOn ψ' S := by
  intro z hz
  apply (hasBasis_opens_closure (ψ' z)).tendsto_right_iff.mpr
  rintro V ⟨hv,ho⟩
  obtain ⟨U,hu,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hl z hz (ho.mem_nhds hv))
  obtain ⟨W,hw,hwo,hm⟩ := _root_.mem_nhds_iff.mp hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hwo.mem_nhds hm)] with w hs hW
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd hs)
  apply isClosed_closure.mem_of_tendsto (hl w hs)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hwo.mem_nhds hW)] with y hy hy'
  exact subset_closure (hsub ⟨hw hy',hy⟩)

variable [T2Space M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {ψ : Model → M} {η : Model → ℝ} {D : Set Model} {p : M}

theorem branch_limit (h : SectionOn t Y ψ η D) (hc : Convex ℝ D)
    (ht : D ⊆ J.carrier ×ˢ univ)
    (hp : p ∈ closure (ψ '' D)) (c : ClockChart I J t p)
    (he : ⇑c.e = coordinates t Y) :
    Tendsto ψ (𝓝[D] (coordinates t Y p)) (𝓝 p) := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp c.isOpen _ (c.mem_W c.mem)
  let V := ball (c.e p) δ
  have hm : c.e p ∈ V := mem_ball_self hδ
  have hi : D ∩ V ⊆ c.e.target := by
    rw [c.target]
    exact fun _ hz => ⟨hsub hz.2,ht hz.1⟩
  have ho : IsOpen (c.e.source ∩ c.e ⁻¹' V) :=
    c.continuous.isOpen_inter_preimage c.open_source isOpen_ball
  obtain ⟨q,⟨hqs,hqv⟩,z,hz,rfl⟩ := mem_closure_iff.mp hp _ ho ⟨c.mem,hm⟩
  have hl (w) (hw : w ∈ D) : c.e (ψ w) = w := by rw [he]; exact h.left w hw
  have heq : EqOn c.e.symm ψ (D ∩ V) := by
    apply inverse_agreement_on (F := ⇑c.e) (hc.inter (convex_ball _ _)).isPreconnected
      (c.continuous_inv.mono hi) (h.continuous.mono inter_subset_left)
    · exact fun w hw => (c.e.right_inv (hi hw)).trans (hl w hw.1).symm
    · exact fun w hw => ⟨c.e.source,c.open_source.mem_nhds (c.e.map_target (hi hw)),c.e.injOn⟩
    · change c.e (ψ z) ∈ V at hqv
      rw [hl z hz] at hqv
      exact ⟨z,⟨hz,hqv⟩,(congrArg c.e.symm (hl z hz)).symm.trans (c.e.left_inv hqs)⟩
  have hw : D ∩ V ∈ 𝓝[D] (c.e p) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hm))
  have hc' := (c.continuous_inv (c.e p) (c.e.map_source c.mem)).mono_of_mem_nhdsWithin
    (mem_of_superset hw hi)
  have hh := hc'.tendsto.congr' (heq.eventuallyEq_of_mem hw)
  rw [c.e.left_inv c.mem] at hh
  rw [← he]
  exact hh

end Curvature.Registration.Crossing
