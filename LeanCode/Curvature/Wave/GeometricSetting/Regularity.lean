import Curvature.Wave.GeometricSetting.Partials
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Recovering the full coordinate jet

In `st:wave:geometric-setting` the hypotheses at a face are recursive
partial derivative tests. They imply joint regularity on the domain.
Apply the continuous-partials criterion in the interior, then extend the
differential over the closure of a small convex neighbourhood.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.CoordinateDomain

variable {d k : ℕ} {O : CoordinateDomain d} {p : Point d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E}

private theorem local_convex (hp : p ∈ O.carrier) :
    ∃ V : Set (Point d), IsOpen V ∧ Convex ℝ V ∧ closure V ⊆ O.carrier ∧
      closure V ∈ 𝓝[O.carrier] p := by
  cases h : O.cap with
  | none =>
    obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp ((O.open_of_none h).mem_nhds hp)
    exact ⟨ball p r,isOpen_ball,convex_ball _ _,closure_ball_subset_closedBall.trans hB,
      mem_of_superset (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) subset_closure⟩
  | some T =>
    obtain ⟨ht,W,hw,he⟩ := O.slab_of_some h
    rw [he] at hp ⊢
    obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds hp.2)
    let S := Ioo 0 T ×ˢ (univ : Set (Eucl d))
    have hc : closure S = slab T := by
      rw [show S = _ from rfl,closure_prod_eq,closure_Ioo ht.ne,closure_univ]
      ext; simp [slab]
    refine ⟨ball p r ∩ S,isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ),
      (convex_ball _ _).inter ((convex_Ioo 0 T).prod convex_univ),?_,?_⟩
    · exact subset_inter ((closure_mono inter_subset_right).trans hc.subset)
        ((closure_mono inter_subset_left).trans (closure_ball_subset_closedBall.trans hB))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)]
        with y hy hy'
      exact isOpen_ball.inter_closure ⟨hy',by rw [hc]; exact hy.1⟩

private theorem extend_differential {A : Point d → Point d →L[ℝ] E}
    (hc : ContinuousOn f O.carrier) (ha : ContinuousOn A O.carrier)
    (hd : ∀ q ∈ interior O.carrier, HasFDerivAt f (A q) q)
    (hp : p ∈ O.carrier) : HasFDerivWithinAt f (A p) O.carrier p := by
  obtain ⟨V,ho,hv,hs,hn⟩ := local_convex hp
  have hi := subset_closure.trans hs
  have hint := interior_maximal hi ho
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin ?_ hn
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hd q (hint hq)).differentiableAt.differentiableWithinAt) hv ho
    (fun q hq => (hc q (hs hq)).mono hi) ?_
  exact (show Tendsto A (𝓝[V] p) (𝓝 (A p)) from (ha p hp).mono hi).congr'
    (by filter_upwards [self_mem_nhdsWithin] with q hq using (hd q (hint hq)).fderiv.symm)

private theorem time_interior (hp : p ∈ interior O.carrier) (hf : O.HasOrder (k+1) f) :
    HasDerivAt (fun r => f (r,p.2)) (O.derivative 0 f p) p.1 := by
  apply HasDerivWithinAt.hasDerivAt (hf.has (interior_subset hp) 0)
  cases h : O.cap with
  | none => simp [parameters,h]
  | some T =>
    obtain ⟨_,W,_,he⟩ := O.slab_of_some h
    have hc : ContinuousAt (fun t => (t,p.2)) p.1 := by fun_prop
    have hn : ∀ᶠ t in 𝓝 p.1, (t,p.2) ∈ O.carrier :=
      hc.eventually (mem_interior_iff_mem_nhds.mp hp)
    rw [he] at hn
    simp only [parameters,h,Fin.cases_zero,origin]
    exact hn.mono fun _ ht => ht.1

private theorem spatial_has (hp : p ∈ O.carrier) (hf : O.HasOrder (k+1) f) :
    HasFDerivAt (fun x => f (p.1,x))
      (∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight
        (O.derivative j.succ f p)) p.2 := by
  let S := {x | (p.1,x) ∈ O.carrier}
  have ho : IsOpen S := by
    cases h : O.cap with
    | none => exact (O.open_of_none h).preimage (continuous_const.prodMk continuous_id)
    | some T =>
      obtain ⟨_,W,hw,he⟩ := O.slab_of_some h
      rw [he] at hp
      have hh : S = (fun x => (p.1,x)) ⁻¹' W :=
        Set.ext fun x => by
          change (p.1,x) ∈ O.carrier ↔ _
          rw [he]
          exact ⟨fun h => h.2,fun h => ⟨hp.1,h⟩⟩
      rw [hh]
      exact hw.preimage (continuous_const.prodMk continuous_id)
  have hc := Optical.coordinate_partials (f := fun x => f (p.1,x))
    (A := fun j x => O.derivative j.succ f (p.1,x)) ho
    (fun j => (hf.cont_derivative j.succ).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => hx))
    (fun j x hx => hasDerivWithinAt_univ.mp (hf.has hx j.succ))
  have hd := ((hc.1.differentiableOn one_ne_zero).differentiableAt
    (ho.mem_nhds (show p.2 ∈ S from hp))).hasFDerivAt
  have he : fderiv ℝ (fun x => f (p.1,x)) p.2 =
      ∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight (O.derivative j.succ f p) := by
    ext v
    rw [hc.2 _ hp,sum_apply]
    rfl
  rw [← he]
  exact hd

theorem HasOrder.joint {r : ℕ} (h : O.HasOrder r f) : ContDiffOn ℝ r f O.carrier := by
  induction r generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    unfold HasOrder at h
    cases he : O.cap <;> rw [he] at h
    · exact h.continuousOn
    · exact h
  | succ k ih =>
    let L := ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
    let A (p : Point d) := L (O.derivative 0 f p)
    let B (p : Point d) := ∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight
      (O.derivative j.succ f p)
    have ha : ContDiffOn ℝ k A O.carrier := L.contDiff.comp_contDiffOn (ih (h.derivative 0))
    have hb : ContDiffOn ℝ k B O.carrier := ContDiffOn.sum fun j _ =>
      ((ContinuousLinearMap.smulRightL ℝ (Eucl d) E) (EuclideanSpace.proj j)).contDiff.comp_contDiffOn
        (ih (h.derivative j.succ))
    have hd := (Optical.continuous_partials (f := f) isOpen_interior
      (ha.continuousOn.mono interior_subset) (hb.continuousOn.mono interior_subset)
      (fun _ hp => (time_interior hp h).hasFDerivAt)
      (fun _ hp => spatial_has (interior_subset hp) h)).2
    let D (p : Point d) := (A p).coprod (B p)
    have hD : ContDiffOn ℝ k D O.carrier := by
      have H := (ha.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ (Eucl d)))).add
        (hb.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ (Eucl d))))
      exact H.congr fun p _ => (ContinuousLinearMap.comp_fst_add_comp_snd _ _).symm
    have hw (p : Point d) (hp : p ∈ O.carrier) := extend_differential h.cont hD.continuousOn hd hp
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin O.uniqueDiff]
    exact ⟨fun p hp => (hw p hp).differentiableWithinAt,by simp,
      hD.congr fun p hp => (hw p hp).fderivWithin (O.uniqueDiff p hp)⟩

theorem Smooth.joint (h : O.Smooth f) : ContDiffOn ℝ ∞ f O.carrier :=
  contDiffOn_infty.mpr fun k => (h k).joint

theorem HasOrder.eq_fderiv (h : O.HasOrder (k+1) f) (hp : p ∈ O.carrier) (i : Fin (d+1)) :
    O.derivative i f p = fderivWithin ℝ f O.carrier p (Mixed.slabAxis i) :=
  derivative_of_fderivWithin hp (h.joint.differentiableOn (by simp) _ hp) i

/-- Conversely a within-domain smooth chart field supplies all the recursive
coordinate derivatives. In particular no extension to a larger time interval
is needed when taking wave data from an existing chart. -/
theorem hasOrder_of_joint {r : ℕ} (h : ContDiffOn ℝ r f O.carrier) : O.HasOrder r f := by
  induction r generalizing f with
  | zero =>
    unfold HasOrder
    cases O.cap
    · exact h
    · exact h.continuousOn
  | succ k ih =>
    have hd := h.differentiableOn (by simp)
    have hD (i) : ContDiffOn ℝ k (O.derivative i f) O.carrier := by
      have hh : ContDiffOn ℝ k (fderivWithin ℝ f O.carrier) O.carrier :=
        h.fderivWithin O.uniqueDiff (by simp)
      refine (hh.clm_apply (contDiffOn_const (c := Mixed.slabAxis i))).congr ?_
      exact fun q hq => derivative_of_fderivWithin hq (hd q hq) i
    have hh (q) (hq : q ∈ O.carrier) (i) :
        O.HasPartial i f (O.derivative i f q) q := by
      rw [derivative_of_fderivWithin hq (hd q hq)]
      exact has_of_fderivWithin hq (hd q hq) i
    unfold HasOrder
    cases he : O.cap with
    | none => exact h
    | some T =>
      have hr (i) : RegularOrder T O.carrier k (O.derivative i f) := by
        have hc := ih (hD i)
        unfold HasOrder at hc
        rwa [he] at hc
      have ht := hr 0
      have hc := (hD 0).continuousOn
      rw [O.derivative_zero he] at ht hc
      refine ⟨⟨h.continuousOn,?_,?_,hc,fun j => (hD j.succ).continuousOn⟩,
        ht,fun j => hr j.succ⟩
      · intro q hq
        have H := hh q hq 0
        rw [O.derivative_zero he] at H
        simpa [HasPartial,curve,parameters,origin,he] using H
      · intro j q hq
        exact hasDerivWithinAt_univ.mp (hh q hq j.succ)

theorem hasOrder_iff_joint {r : ℕ} :
    O.HasOrder r f ↔ ContDiffOn ℝ r f O.carrier :=
  ⟨HasOrder.joint,hasOrder_of_joint⟩

theorem smooth_iff_joint : O.Smooth f ↔ ContDiffOn ℝ ∞ f O.carrier :=
  ⟨Smooth.joint,fun h k => hasOrder_of_joint (contDiffOn_infty.mp h k)⟩

end Curvature.Wave.CoordinateDomain
