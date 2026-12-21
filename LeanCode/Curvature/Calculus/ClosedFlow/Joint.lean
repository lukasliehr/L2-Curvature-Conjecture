import Curvature.Calculus.ClosedFlow.Spatial

/-!
# Joint smoothness of the fixed-initial-time flow

For `st:fm094-1:closed-flow`, the clamped field is smooth in space
and continuous in time on an open set. Every spatial jet of its flow
has a continuous first time derivative there. Bootstrap only on the
part of this domain having times in the original closed interval.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Parabolic Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {D : Set (ℝ × E)} {O : Set E} {V : ℝ × E → E}

private theorem restrict_partials {z A : ℝ × E → F} {B : ℝ × E → E →L[ℝ] F} {k : ℕ}
    (hab : a < b) (ho : IsOpen D) (hc : ContinuousOn A D) (hd : ContinuousOn B D)
    (ht : ∀ p ∈ D, HasDerivAt (fun t => z (t,p.2)) (A p) p.1)
    (hx : ∀ p ∈ D, HasFDerivAt (fun x => z (p.1,x)) (B p) p.2)
    (hA : ContDiffOn ℝ k A (strip a b D)) (hB : ContDiffOn ℝ k B (strip a b D)) :
    ContDiffOn ℝ (k+1 : ℕ) z (strip a b D) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  let A' (p : ℝ × E) := L (A p)
  have hc' : ContinuousOn A' D := L.continuous.comp_continuousOn hc
  have he := (Optical.continuous_partials (f := z) ho hc' hd
    (fun p hp => (ht p hp).hasFDerivAt) hx).2
  have hs := strip_unique hab ho
  have ha : ContDiffOn ℝ k A' (strip a b D) := L.contDiff.comp_contDiffOn hA
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hs]
  refine ⟨fun p hp => (he p hp.2).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have HH := (ha.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
    (hB.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  exact HH.congr fun p hp => ((he p hp.2).hasFDerivWithinAt.fderivWithin (hs p hp)).trans
    (ContinuousLinearMap.comp_fst_add_comp_snd _ _).symm

theorem smooth_from_spatial {z W : ℝ × E → F}
    (hab : a < b) (ho : IsOpen D)
    (hz : SpatialRegular ⊤ D z) (hw : SpatialRegular ⊤ D W)
    (ht : ∀ p ∈ D, ∀ j, HasDerivAt (fun t => spatialJet j z (t,p.2)) (spatialJet j W p) p.1)
    (hv : ∀ k : ℕ, ContDiffOn ℝ k z (strip a b D) → ContDiffOn ℝ k W (strip a b D)) :
    ContDiffOn ℝ ∞ z (strip a b D) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,contDiffOn_zero] using hz.cont.mono
      (show strip a b D ⊆ D from inter_subset_right)
  | succ n ih =>
    have step (m j : ℕ) (h : j + m = n+1) :
        ContDiffOn ℝ m (spatialJet j z) (strip a b D) := by
      induction m generalizing j with
      | zero =>
        rw [Nat.cast_zero,contDiffOn_zero]
        exact (hz.continuous_jet j le_top).mono inter_subset_right
      | succ m hm =>
        let L : (E [×(j+1)]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [×j]→L[ℝ] F) :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E)
            F).toContinuousLinearEquiv.toContinuousLinearMap
        have ha := spatial_jet_joint hab ho j m (f := W) (by
          rw [show j+m = n by omega]
          exact hv n ih)
        have hb : ContDiffOn ℝ m (L ∘ spatialJet (j+1) z) (strip a b D) :=
          (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×(j+1)]→L[ℝ] F)
            (F := E →L[ℝ] (E [×j]→L[ℝ] F)) L).comp_contDiffOn (hm (j+1) (by omega))
        refine restrict_partials hab ho (hw.continuous_jet j le_top)
          (L.continuous.comp_continuousOn (hz.continuous_jet (j+1) le_top))
          (fun p hp => ht p hp j) ?_ ha hb
        intro p hp
        exact (hz.diff_jet j (by simp) p hp).hasFDerivAt
    let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    refine (L.contDiff.comp_contDiffOn (step (n+1) 0 (by omega))).congr ?_
    intro p _
    simp [L,spatialJet_zero]

variable [FiniteDimensional ℝ E]

/-- Joint position and time dependence on the entire allowed flow domain. -/
theorem smooth_flow (hab : a < b) (ho : IsOpen O)
    (hv : ContDiffOn ℝ ∞ V (Icc a b ×ˢ O)) (s : ℝ) :
    ContDiffOn ℝ ∞ (sliceFlow (univ ×ˢ O) (clamp a b V) s)
      (strip a b (sliceDomain (univ ×ˢ O) (clamp a b V) s)) := by
  let U := (univ : Set ℝ) ×ˢ O
  let W := clamp a b V
  have hu : IsOpen U := isOpen_univ.prod ho
  have hw := clamp_spatial hab ho hv
  refine smooth_from_spatial hab (isOpen_sliceDomain hu hw le_top s)
    (spatial_sliceFlow hu hw le_top s) (spatial_sliceVelocity hu hw le_top s)
    (fun p hp j => time_jet_sliceFlow hu hw le_top s hp j le_top) ?_
  intro k hk
  let g := fun p : ℝ × E => (p.1,sliceFlow U W s p)
  have hm : MapsTo g (strip a b (sliceDomain U W s)) (Icc a b ×ˢ O) := by
    intro p hp
    have h := flow_solution hu hw le_top (initial_mem hp.2)
    exact ⟨hp.1.1,(h.graph p.1 hp.2).2⟩
  have hd := (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).comp
    (contDiffOn_fst.prodMk hk) hm
  exact hd.congr fun p hp => clamp_eq hp.1.1

end Curvature.Calculus.ClosedFlow
