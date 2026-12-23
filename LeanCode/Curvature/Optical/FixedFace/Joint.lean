import Curvature.Optical.FixedFace.Charts
import Curvature.Optical.Flow.Joint
import Curvature.Optical.Flow.Smooth
import Curvature.Optical.TimeLocalInverse

/-!
# Joint smoothness of the leaf charts

For `st:fm109-2:fixed-face-data`. Near a time `t₀` the family is the flow of a local extension of
the velocity nV, applied to the smooth slice map `Φ_{t₀}`. The two agree along each ray, because
two integral curves on an interval which meet once coincide. The inverse of the family is smooth
by the local inverse with time as a parameter.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Heat.Plane (X)

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I J : Set ℝ} {W : ℝ × E → E} {z w : ℝ → E} {s : ℝ}

/-- Integral curves of a field with local smooth extensions agree on an interval if they meet. -/
theorem slab_unique (hW : Slab.Smooth I W) (hJ : J ⊆ I) (hc : J.OrdConnected)
    (hz : ∀ t ∈ J, HasDerivWithinAt z (W (t,z t)) J t)
    (hw : ∀ t ∈ J, HasDerivWithinAt w (W (t,w t)) J t) (hs : s ∈ J) (he : z s = w s) :
    EqOn z w J := by
  have hcz : ContinuousOn z J := fun t ht => (hz t ht).continuousWithinAt
  have hcw : ContinuousOn w J := fun t ht => (hw t ht).continuousWithinAt
  have hloc : ∀ t ∈ J, z t = w t → ∀ᶠ r in 𝓝[J] t, z r = w r := by
    intro t ht h
    obtain ⟨U,G,ho,hu,hG,hg⟩ := (hW (t,z t) ⟨hJ ht,mem_univ _⟩).open_extension
    have hz' : ∀ᶠ r in 𝓝[J] t, (r,z r) ∈ U :=
      (continuousWithinAt_id.prodMk (hcz t ht)).eventually (ho.mem_nhds hu)
    have hw' : ∀ᶠ r in 𝓝[J] t, (r,w r) ∈ U :=
      (continuousWithinAt_id.prodMk (hcw t ht)).eventually
        (ho.mem_nhds (show (t,w t) ∈ U by rwa [← h]))
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp (hz'.and hw')
    let Q := Metric.ball t δ ∩ J
    have hQ : Q.OrdConnected := by
      change (Metric.ball t δ ∩ J).OrdConnected
      rw [Real.ball_eq_Ioo]
      exact ordConnected_Ioo.inter hc
    have ht' : t ∈ Q := ⟨Metric.mem_ball_self hδ,ht⟩
    have key {y : ℝ → E} (hy : ∀ t ∈ J, HasDerivWithinAt y (W (t,y t)) J t)
        (hU : ∀ r ∈ Q, (r,y r) ∈ U) : Solution U G Q y :=
      ⟨⟨t,ht'⟩,hQ,fun r hr => ((hy r hr.2).continuousWithinAt).mono inter_subset_right,hU,
        fun _ r hr => by
          rw [hg ⟨⟨hJ hr.2,mem_univ _⟩,hU r hr⟩]
          exact (hy r hr.2).mono inter_subset_right⟩
    have hag := (key hz fun r hr => (hb hr).1).agree (key hw fun r hr => (hb hr).2) ho
      (spatialRegular_of_smooth ho hG) le_top ht' ht' h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ),self_mem_nhdsWithin]
      with r hr hr'
    exact hag ⟨⟨hr,hr'⟩,hr,hr'⟩
  intro t ht
  refine (hc.isPreconnected.induction₂' (fun x y => (z x = w x ↔ z y = w y)) (fun x hx => ?_)
    (fun x y v _ _ _ h₁ h₂ => h₁.trans h₂) hs ht).mp he
  by_cases h : z x = w x
  · filter_upwards [hloc x hx h] with y hy
    exact ⟨iff_of_true h hy,iff_of_true hy h⟩
  · filter_upwards [((hcz x hx).sub (hcw x hx)).eventually_ne (sub_ne_zero.mpr h)] with y hy
    have hy' := sub_ne_zero.mp hy
    exact ⟨iff_of_false h hy',iff_of_false hy' h⟩

end Uniqueness

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {t : ℝ}

namespace Charts

/-- The spatial velocity nV of the rays. -/
def speed (z : ChartPoint) : ChartSpace := B.n z • V B C.U z

theorem speed_smooth : Slab.Smooth (Icc 0 S) C.speed := by
  obtain ⟨θ,hθ⟩ := NormedSpace.sphere_nonempty (E := ChartSpace) (x := 0) |>.mpr zero_le_one
  have h := C.phase.smooth_velocity ⟨θ,hθ⟩
  have he : (product B).velocity C.family ⟨θ,hθ⟩ = C.speed := by
    funext z
    rw [NormalizedPhase.Product.velocity,V_eq]
    rfl
  rwa [he] at h

theorem ray (ht : t ∈ Icc 0 S) (w : ℝ × X) :
    HasDerivWithinAt (fun r => C.Φ r w) (C.speed (t,C.Φ t w)) (Icc 0 S) t := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ChartSpace).hasFDerivAt.comp_hasDerivWithinAt t
    (C.velocity t ht w)
  convert! h using 1
  simp [speed,L,Lapse.Fields.T]

/-- The charts are jointly smooth in the time and the coordinates, up to the caps. -/
theorem joint : Slab.Smooth (Icc 0 S) fun z : ℝ × (ℝ × X) => C.Φ z.1 z.2 := by
  rintro ⟨t₀,w₀⟩ ⟨ht₀,-⟩
  obtain ⟨U,G,ho,hu,hG,hg⟩ :=
    (C.speed_smooth (t₀,C.Φ t₀ w₀) ⟨ht₀,mem_univ _⟩).open_extension
  have hr := spatialRegular_of_smooth ho hG
  let j : ℝ × (ℝ × X) → ℝ × ℝ × ChartSpace := fun p => (p.1,t₀,C.Φ t₀ p.2)
  have hj : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk (contDiff_const.prodMk ((C.Φ t₀).contMDiff.contDiff.comp contDiff_snd))
  have hf : ContDiffOn ℝ ∞ (flow U G) (flowDomain U G) := by
    simpa using contDiffOn_flow (ℓ := ⊤) ho hr le_top hG
  refine Slab.germ_iff.mpr ⟨j ⁻¹' flowDomain U G,flow U G ∘ j,
    (isOpen_flowDomain ho hr le_top).preimage hj.continuous,
    (flow_initial ho hr le_top hu).1,hf.comp hj.contDiffOn fun _ h => h,?_⟩
  rintro ⟨t,w⟩ ⟨⟨ht,-⟩,hm⟩
  have hi : (t₀,C.Φ t₀ w) ∈ U := initial_mem hm
  have hs := flow_solution ho hr le_top hi
  let J := flowTime U G t₀ (C.Φ t₀ w) ∩ Icc 0 S
  have h0 : t₀ ∈ J := ⟨(flow_initial ho hr le_top hi).1,ht₀⟩
  have h := slab_unique (J := J) C.speed_smooth inter_subset_right
    ((flowTime_interval U G t₀ _).inter ordConnected_Icc)
    (z := trajectory U G t₀ (C.Φ t₀ w)) (w := fun r => C.Φ r w)
    (fun r hr => by
      have H := (hs.hasDerivWithinAt r hr.1).mono (inter_subset_left (t := Icc 0 S))
      rwa [hg ⟨⟨hr.2,mem_univ _⟩,hs.graph r hr.1⟩] at H)
    (fun r hr => (C.ray hr.2 w).mono inter_subset_right) h0 (flow_initial ho hr le_top hi).2
  exact h ⟨hm,ht⟩

theorem slice_deriv (ht : t ∈ Icc 0 S) {G : ℝ × (ℝ × X) → ChartSpace} {U : Set (ℝ × (ℝ × X))}
    (ho : IsOpen U) {w : ℝ × X} (hw : (t,w) ∈ U)
    (hg : EqOn G (fun z => C.Φ z.1 z.2) (Slab.side (Icc 0 S) (ℝ × X) ∩ U)) :
    fderiv ℝ (fun y => G (t,y)) w = fderiv ℝ (C.Φ t) w := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (ho.mem_nhds hw)] with y hy
  exact hg ⟨⟨ht,mem_univ _⟩,hy⟩

theorem slice_invertible (t : ℝ) (w : ℝ × X) : (fderiv ℝ (C.Φ t) w).IsInvertible :=
  NormalizedPhase.fderiv_invertible (f := C.Φ t) (g := (C.Φ t).symm)
    ((C.Φ t).contMDiff.contDiff.differentiable (by simp))
    ((C.Φ t).symm.contMDiff.contDiff.differentiable (by simp)) (C.Φ t).symm_apply_apply
    (C.Φ t).apply_symm_apply w

/-- The coordinates of a point are jointly smooth in the time and the point, up to the caps. -/
theorem joint_symm : Slab.Smooth (Icc 0 S) fun z : ℝ × ChartSpace => (C.Φ z.1).symm z.2 := by
  rintro ⟨t₀,x₀⟩ ⟨ht₀,-⟩
  let ψ := (prependTime 2).symm
  let w₀ := (C.Φ t₀).symm x₀
  obtain ⟨U,G,ho,hu,hG,hg⟩ := (C.joint (t₀,w₀) ⟨ht₀,mem_univ _⟩).open_extension
  let F : ℝ × (ℝ × X) → ℝ × X := fun z => ψ (C.Φ z.1 z.2)
  have hi : (fderiv ℝ (fun y => ψ (G (t₀,y))) w₀).IsInvertible := by
    have hd : DifferentiableAt ℝ (fun y => G (t₀,y)) w₀ :=
      ((hG.contDiffAt (ho.mem_nhds hu)).comp w₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have h := (ψ.hasFDerivAt.comp w₀ hd.hasFDerivAt).fderiv
    rw [C.slice_deriv ht₀ ho hu hg] at h
    refine (congrArg ContinuousLinearMap.IsInvertible h).mpr ?_
    exact (show (ψ : ChartSpace →L[ℝ] ℝ × X).IsInvertible from ⟨ψ,rfl⟩).comp
      (C.slice_invertible t₀ w₀)
  obtain ⟨e,-,-,-,ht,-,hs,h1,-,-,hm,hinv⟩ := time_local_inverse (J := Icc 0 S) (p := (t₀,w₀))
    (F := F) (G := fun z => ψ (G z)) ho ⟨hu,ht₀,mem_univ _⟩ (ψ.contDiff.comp_contDiffOn hG)
    (fun z hz => congrArg ψ (hg ⟨hz.2,hz.1⟩)) hi
  let a : ℝ × ChartSpace → ℝ × (ℝ × X) := fun z => (z.1,ψ z.2)
  have ha : ContDiff ℝ ∞ a := contDiff_fst.prodMk (ψ.contDiff.comp contDiff_snd)
  refine Slab.germ_iff.mpr ⟨a ⁻¹' e.target,fun z => (e.symm (a z)).2,
    e.open_target.preimage ha.continuous,?_,?_,?_⟩
  · have he : F (t₀,w₀) = ψ x₀ := congrArg ψ ((C.Φ t₀).apply_symm_apply x₀)
    rw [he] at ht
    exact ht
  · exact contDiff_snd.comp_contDiffOn (hs.comp ha.contDiffOn fun _ h => h)
  · rintro ⟨t,x⟩ ⟨⟨ht',-⟩,hx⟩
    have hq : a (t,x) ∈ e.target ∩ (Icc 0 S ×ˢ univ) := ⟨hx,ht',mem_univ _⟩
    have h := hinv.2 hq
    have h₁ : (e.symm (a (t,x))).1 = t := h1 _ hx
    have h₂ : ψ (C.Φ (e.symm (a (t,x))).1 (e.symm (a (t,x))).2) = ψ x := congrArg Prod.snd h
    rw [h₁] at h₂
    refine (C.Φ t).injective ?_
    exact (ψ.injective h₂).trans ((C.Φ t).apply_symm_apply x).symm

/-- The map `(t,v,y) ↦ Φ_t(v,y)` is bijective onto the slab. -/
theorem bijective : BijOn (fun z : ℝ × (ℝ × X) => ((z.1,C.Φ z.1 z.2) : ChartPoint))
    (Icc 0 S ×ˢ univ) (Lapse.slab S) := by
  refine ⟨fun z hz => ⟨hz.1,mem_univ _⟩,fun z _ w _ h => ?_,fun z hz => ?_⟩
  · obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    dsimp only at h₁ h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ ((C.Φ w.1).injective h₂)
  · exact ⟨(z.1,(C.Φ z.1).symm z.2),⟨hz.1,mem_univ _⟩,
      Prod.ext rfl ((C.Φ z.1).apply_symm_apply z.2)⟩

end Charts
end Curvature.Optical.FixedFace
