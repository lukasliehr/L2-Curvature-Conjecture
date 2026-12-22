import Curvature.Einstein.Calculus
import Curvature.Graph.AmbientSmooth
import Curvature.Introduction.AtlasBackground

/-!
# A moving preimage inside a compact spatial ball

Lemma 27.65 (`st:fd029-7:spatial-fibre`). The time-preserving inverse
is taken separately in each ambient germ. The augmented image of the
compact cylinder outside an inverse chart is closed, so a fibre inside
the chart stays inside it for nearby times, including at the caps.
-/

open Filter Metric Set
open scoped ContDiff Topology

namespace Curvature.Einstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Set ℝ} {s r R : ℝ} {y z : E} {P : ℝ × E → E}

namespace SpatialFibre

/-- Inverse in the joint time and value variables. The inverse takes
values in the open spatial ball even on the ambient target. Its two
identities for the original map only require times in the actual set. -/
theorem local_inverse (hr : r ∈ I) (hy : y ∈ ball (0 : E) R) (he : P (r,y) = z)
    (hg : Coarea.ExtendsAt ∞ (I ×ˢ closedBall (0 : E) R) (r,y) P)
    (hd : Function.Injective (fderiv ℝ (fun x => P (r,x)) y)) :
    ∃ (Y : ℝ × E → E) (U V : Set (ℝ × E)), IsOpen U ∧ (r,y) ∈ U ∧
      IsOpen V ∧ (r,z) ∈ V ∧ ContDiffOn ℝ ∞ Y V ∧ Y (r,z) = y ∧
      MapsTo Y V (ball (0 : E) R) ∧
      (∀ q ∈ V, q.1 ∈ I → P (q.1,Y q) = q.2) ∧
      ∀ p ∈ (I ×ˢ closedBall (0 : E) R) ∩ U, Y (p.1,P p) = p.2 := by
  obtain ⟨g,O,ho,hm,hg,ha⟩ := hg
  let W := O ∩ Prod.snd ⁻¹' ball (0 : E) R
  have hw : IsOpen W := ho.inter (isOpen_ball.preimage continuous_snd)
  have hp : (r,y) ∈ W := ⟨hm,hy⟩
  have hs : (fun x => g (r,x)) =ᶠ[𝓝 y] fun x => P (r,x) := by
    have hc : Continuous (fun x : E => (r,x)) := continuous_const.prodMk continuous_id
    filter_upwards [(hw.preimage hc).mem_nhds hp] with x hx
    exact ha ⟨⟨hr,ball_subset_closedBall hx.2⟩,hx.1⟩
  rw [← hs.fderiv_eq] at hd
  obtain ⟨e,he',hsrc,hsub,_,hinv,ht⟩ :=
    augmented_inverse hw hp (hg.mono inter_subset_left) (by simp) hd
  have hf (p) (hp : p ∈ (I ×ˢ closedBall (0 : E) R) ∩ e.source) :
      e p = (p.1,P p) := by
    rw [he']
    exact Prod.ext rfl (ha ⟨hp.1,(hsub hp.2).1⟩)
  have heq : e (r,y) = (r,z) := by
    rw [hf _ ⟨⟨hr,ball_subset_closedBall hy⟩,hsrc⟩,he]
  have hb (q) (hq : q ∈ e.target) : (e.symm q).2 ∈ ball (0 : E) R :=
    (hsub (e.map_target hq)).2
  refine ⟨fun q => (e.symm q).2,e.source,e.target,e.open_source,hsrc,e.open_target,
    heq ▸ e.map_source hsrc,hinv.snd,?_,fun q hq => hb q hq,?_,?_⟩
  · rw [← heq]
    exact congrArg Prod.snd (e.left_inv hsrc)
  · intro q hq hi
    have hp : e.symm q ∈ I ×ˢ closedBall (0 : E) R :=
      ⟨(ht q hq).symm ▸ hi,ball_subset_closedBall (hb q hq)⟩
    have h := (hf _ ⟨hp,e.map_target hq⟩).symm.trans (e.right_inv hq)
    rw [← ht q hq]
    exact congrArg Prod.snd h
  · intro p hp
    rw [← hf p hp]
    exact congrArg Prod.snd (e.left_inv hp.2)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem buffer {D : Set E} {U : Set (ℝ × E)}
    (hk : IsCompact (I ×ˢ D)) (hc : ContinuousOn P (I ×ˢ D))
    (ho : IsOpen U) (hu : ∀ x ∈ D, P (r,x) = z → (r,x) ∈ U) :
    ∀ᶠ t in 𝓝[I] r, ∀ x ∈ D, P (t,x) = z → (t,x) ∈ U := by
  let F : ℝ × E → ℝ × E := fun p => (p.1,P p)
  have hf : ContinuousOn F (I ×ˢ D) := continuous_fst.continuousOn.prodMk hc
  have hl := ((hk.diff ho).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hn : (r,z) ∉ F '' ((I ×ˢ D) \ U) := by
    rintro ⟨⟨u,x⟩,hp,he⟩
    have h : u = r := congrArg Prod.fst he
    subst u
    exact hp.2 (hu x hp.1.2 (congrArg Prod.snd he))
  have ht : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hl.isOpen_compl.preimage ht).mem_nhds hn)] with t hi h x hx he
  exact by_contra fun hm => h ⟨(t,x),⟨⟨hi,hx⟩,hm⟩,Prod.ext rfl he⟩

private theorem locally_iff (hk : IsCompact (I ×ˢ closedBall (0 : E) R))
    (hc : ContinuousOn P (I ×ˢ closedBall (0 : E) R))
    (hg : ∀ p ∈ I ×ˢ closedBall (0 : E) R, Coarea.ExtendsAt ∞ (I ×ˢ closedBall 0 R) p P)
    (hreg : ∀ t ∈ I, ∀ x ∈ closedBall (0 : E) R, P (t,x) = z →
      x ∈ ball (0 : E) R ∧ Function.Injective (fderiv ℝ (fun w => P (t,w)) x))
    (hr : r ∈ I) :
    ∀ᶠ t in 𝓝[I] r, (∃! x, x ∈ closedBall (0 : E) R ∧ P (r,x) = z) ↔
      ∃! x, x ∈ closedBall (0 : E) R ∧ P (t,x) = z := by
  let D := closedBall (0 : E) R
  have hchart (x) (hx : x ∈ D) (he : P (r,x) = z) :=
    local_inverse hr (hreg r hr x hx he).1 he (hg _ ⟨hr,hx⟩) (hreg r hr x hx he).2
  have hline : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  by_cases hm : ∃ x ∈ D, P (r,x) = z
  · obtain ⟨y,hy,he⟩ := hm
    obtain ⟨Y,U,V,ho,hu,hv,hm,hY,hey,hb,hright,hleft⟩ := hchart y hy he
    have hV : ∀ᶠ t in 𝓝[I] r, (t,z) ∈ V :=
      mem_nhdsWithin_of_mem_nhds ((hv.preimage hline).mem_nhds hm)
    by_cases huq : ∀ x ∈ D, P (r,x) = z → x = y
    · have hbuf := buffer hk hc ho (r := r) (z := z) (fun x hx h => by
        rw [huq x hx h]
        exact hu)
      filter_upwards [self_mem_nhdsWithin,hV,hbuf] with t ht htV h
      refine ⟨fun _ => ⟨Y (t,z),⟨ball_subset_closedBall (hb htV),hright _ htV ht⟩,?_⟩,
        fun _ => ⟨y,⟨hy,he⟩,fun x hx => huq x hx.1 hx.2⟩⟩
      intro x hx
      have H : Y (t,P (t,x)) = x := hleft _ ⟨⟨ht,hx.1⟩,h x hx.1 hx.2⟩
      rw [hx.2] at H
      exact H.symm
    · push Not at huq
      obtain ⟨w,hw,hew,hne⟩ := huq
      obtain ⟨Z,_,W,_,_,hw',hm',hZ,hez,hb',hright',_⟩ := hchart w hw hew
      have hZ' : ContinuousAt (fun t => Z (t,z)) r :=
        (hZ.continuousOn.continuousAt (hw'.mem_nhds hm')).comp
          (f := fun t => (t,z)) hline.continuousAt
      have hY' : ContinuousAt (fun t => Y (t,z)) r :=
        (hY.continuousOn.continuousAt (hv.mem_nhds hm)).comp
          (f := fun t => (t,z)) hline.continuousAt
      have hsep := (hZ'.ne_iff_eventually_ne hY').mp (by simpa only [hez,hey] using hne)
      filter_upwards [self_mem_nhdsWithin,hV,mem_nhdsWithin_of_mem_nhds
        ((hw'.preimage hline).mem_nhds hm'),hsep.filter_mono nhdsWithin_le_nhds]
        with t ht htV htW h
      exact iff_of_false (fun H => hne (H.unique ⟨hw,hew⟩ ⟨hy,he⟩)) (fun H => h
        (H.unique ⟨ball_subset_closedBall (hb' htW),hright' _ htW ht⟩
          ⟨ball_subset_closedBall (hb htV),hright _ htV ht⟩))
  · have hbuf := buffer hk hc isOpen_empty (r := r) (z := z)
      (fun x hx he => (hm ⟨x,hx,he⟩).elim)
    filter_upwards [hbuf] with t ht
    refine iff_of_false (fun H => hm H.exists) ?_
    rintro ⟨x,⟨hx,he⟩,_⟩
    exact ht x hx he

end SpatialFibre

/-- Lemma 27.65 (`st:fd029-7:spatial-fibre`). The path stays in the
open ball and is unique among preimages in the full closed ball.
The radius is positive since the open ball contains `z`. -/
theorem spatial_fibre (hs : 0 < s) (hz : z ∈ ball (0 : E) R)
    (hg : ∀ p ∈ Icc 0 s ×ˢ closedBall (0 : E) R,
      Coarea.ExtendsAt ∞ (Icc 0 s ×ˢ closedBall 0 R) p P)
    (h0 : ∀ x ∈ closedBall (0 : E) R, P (0,x) = x)
    (hreg : ∀ t ∈ Icc 0 s, ∀ x ∈ closedBall (0 : E) R, P (t,x) = z →
      x ∈ ball (0 : E) R ∧ Function.Injective (fderiv ℝ (fun w => P (t,w)) x)) :
    ∃ Y : ℝ → E, Graph.AmbientSmooth (Icc 0 s) (ball (0 : E) R) Y ∧
      ∀ t ∈ Icc 0 s, P (t,Y t) = z ∧ ∀ x ∈ closedBall (0 : E) R, P (t,x) = z → x = Y t := by
  let I := Icc 0 s
  let D := closedBall (0 : E) R
  have hc : ContinuousOn P (I ×ˢ D) := by
    intro p hp
    obtain ⟨g,O,ho,hm,hg,he⟩ := hg p hp
    have h := ho.mem_nhds hm
    exact (hg.continuousOn.continuousAt h).continuousWithinAt.congr_of_eventuallyEq
      (he.symm.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds h))) (he ⟨hp,hm⟩).symm
  have hk : IsCompact (I ×ˢ D) := isCompact_Icc.prod
    (Introduction.AtlasBackground.compact_of_closed_bounded isClosed_closedBall isBounded_closedBall)
  let Q := fun t => ∃! x, x ∈ D ∧ P (t,x) = z
  have hq : Q 0 := ⟨z,⟨ball_subset_closedBall hz,h0 z (ball_subset_closedBall hz)⟩,
    fun x hx => (h0 x hx.1).symm.trans hx.2⟩
  have hall (t) (ht : t ∈ I) : Q t :=
    (isPreconnected_Icc.induction₂ (fun u v => Q u ↔ Q v)
      (fun _ hu => SpatialFibre.locally_iff hk hc hg hreg hu)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
      (left_mem_Icc.mpr hs.le) ht).mp hq
  have hex (t) (ht : t ∈ I) : ∃ y ∈ D, P (t,y) = z ∧ ∀ x ∈ D, P (t,x) = z → x = y := by
    obtain ⟨y,⟨hy,he⟩,hu⟩ := hall t ht
    exact ⟨y,hy,he,fun x hx h => hu x ⟨hx,h⟩⟩
  choose! Y hb he hu using hex
  have hY (t) (ht : t ∈ I) := hreg t ht _ (hb t ht) (he t ht)
  refine ⟨Y,⟨fun t ht => (hY t ht).1,?_⟩,fun t ht => ⟨he t ht,hu t ht⟩⟩
  intro t ht
  obtain ⟨g,_,V,_,_,hv,hm,hg,_,hb',hright,_⟩ :=
    SpatialFibre.local_inverse ht (hY t ht).1 (he t ht) (hg _ ⟨ht,hb t ht⟩) (hY t ht).2
  have hl : ContDiff ℝ ∞ (fun u : ℝ => (u,z)) := contDiff_id.prodMk contDiff_const
  exact ⟨fun u => g (u,z),_,hv.preimage hl.continuous,hm,hg.comp hl.contDiffOn
    (mapsTo_preimage _ _),fun u h => hu u h.1 _ (ball_subset_closedBall (hb' h.2))
      (hright _ h.2 h.1)⟩

end Curvature.Einstein
