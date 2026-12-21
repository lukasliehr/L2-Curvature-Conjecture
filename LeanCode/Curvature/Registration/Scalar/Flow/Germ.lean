import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Optical.Flow.Maximality

/-!
# Smooth open germs of a closed-time solution

At an arbitrary time, including either face, the section of a
closed-time solution at that time is already smooth in the labels.
Start an open flow from this section with the label appended as a
constant variable. Uniqueness on the intervening segment identifies
the open formula with the original solution on the physical side.

See `sc:registration:scalar-existence`.
-/

open Filter MeasureTheory Module Set Metric
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Optical

section General

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {a b s : ℝ} {D : Set P} {z : ℝ × P → E} {G : ℝ × E × P → E} {p : P}
    {W : Set (ℝ × P)}

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem time_tube (ho : IsOpen W) (hm : (s,p) ∈ W) :
    ∃ V ∈ 𝓝 (s,p), ∀ q ∈ V, ∀ t ∈ uIcc s q.1, (t,q.2) ∈ W := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp ho _ hm
  refine ⟨ball (s,p) ε,ball_mem_nhds _ hε,fun q hq t ht => h ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq ⊢
  refine ⟨?_,hq.2⟩
  have H := (convex_ball s ε).segment_subset (mem_ball_self hε) (show q.1 ∈ ball s ε from hq.1)
  exact H (by rwa [segment_eq_uIcc])

theorem solution_germ (hD : IsOpen D) (hs : s ∈ Icc a b) (hp : p ∈ D)
    (hz : ContDiffOn ℝ ∞ z (Icc a b ×ˢ D))
    (ho : IsOpen W) (hm : (s,p) ∈ W)
    (hG : ContDiffOn ℝ ∞ G {r : ℝ × E × P | (r.1,r.2.2) ∈ W})
    (hd : ∀ x ∈ D, ∀ t ∈ Icc a b, (t,x) ∈ W →
      HasDerivWithinAt (fun r => z (r,x)) (G (t,z (t,x),x)) (Icc a b) t) :
    Coarea.ExtendsAt ∞ (Icc a b ×ˢ D) (s,p) z := by
  let U := {r : ℝ × E × P | (r.1,r.2.2) ∈ W}
  let V := fun r : ℝ × E × P => (G r,(0:P))
  have hu : IsOpen U := ho.preimage (show Continuous (fun r : ℝ × E × P => (r.1,r.2.2)) by fun_prop)
  have hv : ContDiffOn ℝ ∞ V U := hG.prodMk contDiffOn_const
  have hreg := spatialRegular_of_smooth hu hv
  let Z := fun x r => (z (r,x),x)
  have hsol (x) (hx : x ∈ D) (t) (ht : t ∈ Icc a b)
      (hw : ∀ r ∈ uIcc s t, (r,x) ∈ W) :
      Solution U V (uIcc s t) (Z x) := by
    have hsub := uIcc_subset_Icc hs ht
    have hh (r) (hr : r ∈ uIcc s t) :
        HasDerivWithinAt (Z x) (V (r,Z x r)) (uIcc s t) r :=
      ((hd x hx r (hsub hr) (hw r hr)).mono hsub).prodMk (hasDerivWithinAt_const _ _ x)
    exact ⟨⟨s,left_mem_uIcc⟩,ordConnected_Icc,fun r hr => (hh r hr).continuousWithinAt,
      hw,fun _ => hh⟩
  let Y := fun q : ℝ × P => (q.1,s,Z q.2 s)
  have hy : ContDiffOn ℝ ∞ Y (univ ×ˢ D) := by
    have hz' : ContDiffOn ℝ ∞ (fun q : ℝ × P => z (s,q.2)) (univ ×ˢ D) :=
      hz.comp (contDiffOn_const.prodMk contDiffOn_snd) (fun _ hx => ⟨hs,hx.2⟩)
    exact contDiffOn_fst.prodMk (contDiffOn_const.prodMk (hz'.prodMk contDiffOn_snd))
  have hstart : Y (s,p) ∈ flowDomain U V :=
    (flow_initial hu hreg le_top (a := Z p s) (s := s) hm).1
  let R := (univ ×ˢ D) ∩ Y ⁻¹' flowDomain U V
  have hR : IsOpen R := hy.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod hD) (isOpen_flowDomain hu hreg le_top)
  have hF : ContDiffOn ℝ ∞ (fun q => (flow U V (Y q)).1) R :=
    ((smooth_flow hu hv).comp (hy.mono inter_subset_left) inter_subset_right).fst
  obtain ⟨L,hL,hsub⟩ := time_tube ho hm
  obtain ⟨L',hL',ho',hm'⟩ := _root_.mem_nhds_iff.mp hL
  refine ⟨_,R ∩ L',hR.inter ho',⟨⟨⟨trivial,hp⟩,hstart⟩,hm'⟩,hF.mono inter_subset_left,?_⟩
  intro q hq
  have H := hsol q.2 hq.1.2 q.1 hq.1.1 (hsub q (hL' hq.2.2))
  exact congrArg Prod.fst (H.flow_eq hu hreg le_top left_mem_uIcc rfl right_mem_uIcc)

end General

end Curvature.Registration.Scalar
