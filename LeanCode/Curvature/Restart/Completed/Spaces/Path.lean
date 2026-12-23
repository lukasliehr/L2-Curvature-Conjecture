import Curvature.Restart.Completed.Spaces.Frames

/-!
# Strong continuity of the geometric Hessian in time

Step 4 of `st:restart:completed-wave:spaces`. For a fixed element of `E_*` the Hessian array is
continuous in time by `product_tendsto` and dominated convergence for the frame. The uniform bound
of the array by the norm of `E_*` then treats a continuous path. The coordinate basis and every
smooth orthonormal frame are covered.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev
open Background (tendsto_eLpNorm_zero)

variable {g : ℝ → Domain 3 → Form (Domain 3)} {e : ℝ → Domain 3 → Fin 3 → Domain 3}
    {r b Λ : ℝ} {η : Ioc (0:ℝ) 1} {t s : ℝ}

/-- The array of the Hessian on the leaf at time `t` in a frame. -/
def pathArray (g : ℝ → Domain 3 → Form (Domain 3)) (e : ℝ → Domain 3 → Fin 3 → Domain 3) (t : ℝ)
    (u : Graph η) (x : Domain 3) : Gradient 3 (Gradient 3 ℂ) :=
  frameArr (e t x) (leafHessian (g t) u x)

theorem gradient_sub_ae (v w : HomOne) : ((v - w).gradient : Domain 3 → Gradient 3 ℂ) =ᵐ[volume]
    fun x => v.gradient x - w.gradient x := by
  rw [← gradientL_apply,map_sub]
  exact Lp.coeFn_sub _ _

theorem pathArray_sub (t : ℝ) (u u' : Graph η) : pathArray g e t (u - u') =ᵐ[volume]
    fun x => pathArray g e t u x - pathArray g e t u' x := by
  have h₁ := gradient_sub_ae (Graph.position u) (Graph.position u')
  have h₂ := Lp.coeFn_sub (Graph.hessian u) (Graph.hessian u')
  rw [← map_sub] at h₁ h₂
  filter_upwards [h₁,h₂] with x hx hy
  have e₁ : differential (Graph.position (u - u')) x =
      differential (Graph.position u) x - differential (Graph.position u') x := by
    rw [differential,hx,map_sub]
    rfl
  have e₂ : cov₂ (Graph.hessian (u - u') x) =
      cov₂ (Graph.hessian u x) - cov₂ (Graph.hessian u' x) := by
    rw [hy,Pi.sub_apply,map_sub]
  rw [pathArray,pathArray,pathArray,← frameArr_sub]
  congr 1
  ext v w
  simp only [leafHessian,sub_apply,covariant_entry,e₁,e₂]
  ring

section Leaf

variable {G G' : Domain 3 → Form (Domain 3)} {L L' : ℝ} (hG : SliceMetric G Λ L)
    {f : Domain 3 → Fin 3 → Domain 3} (hf : Continuous f)
    (hb : ∀ x, ∀ A : Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ, ‖frameArr (f x) A‖ ≤ Λ * ‖arr₂ A‖)
include hG

/-- The Hessian array in the coordinate basis is square integrable. -/
theorem leafHessian_mem (u : Graph η) : AEStronglyMeasurable (leafHessian G u) volume ∧
    MemLp (fun x => arr₂ (leafHessian G u x)) 2 volume := by
  have hu := graph_localH1 u
  obtain ⟨m₁,m₂⟩ := localH1_measurable hu
  have hA : AEStronglyMeasurable (leafHessian G u) volume := hG.covariant_measurable m₁ m₂
  exact ⟨hA,(arrE₂ 3 ℂ).continuous.comp_aestronglyMeasurable hA,
    (hG.hessian_forward hu (differential_mem _) (second_mem _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (second_mem _).2)⟩

include hf hb

/-- The array in a frame on one leaf, with the factor `Λ(1 + 3ΛLS₃/2)`. -/
theorem leaf_bound (u : Graph η) : MemLp (fun x => frameArr (f x) (leafHessian G u x)) 2 volume ∧
    eLpNorm (fun x => frameArr (f x) (leafHessian G u x)) 2 volume ≤
      ENNReal.ofReal (Λ * (1 + 3 * Λ * L * S₃ / 2)) * ENNReal.ofReal ‖Graph.hessian u‖ := by
  have hΛ := hG.pos
  have hu := graph_localH1 u
  have hm := frameArr_measurable hf (leafHessian_mem hG u).1
  have h₁ : eLpNorm (fun x => frameArr (f x) (leafHessian G u x)) 2 volume ≤
      ENNReal.ofReal Λ * eLpNorm (fun x => arr₂ (leafHessian G u x)) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => hb x _) 2
  have h₂ := h₁.trans (mul_le_mul_right
    (hG.hessian_forward hu (differential_mem _) (second_mem _)) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul hΛ.le,← norm_hessian_eq] at h₂
  exact ⟨⟨hm,h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩,h₂⟩

omit hf in
/-- The change of the metric in a fixed frame. -/
theorem metric_change (u : Graph η) :
    eLpNorm (fun x => frameArr (f x) (leafHessian G u x - leafHessian G' u x)) 2 volume ≤
      ENNReal.ofReal Λ * eLpNorm (fun x => ‖arr₂ (christoffel G x - christoffel G' x)‖ *
        ‖arr (differential (Graph.position u) x)‖) 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  refine (hb x _).trans (mul_le_mul_of_nonneg_left ?_ hG.pos.le)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),← norm_neg,← arr₂_neg]
  refine le_trans (le_of_eq (congrArg (fun A => ‖arr₂ A‖) ?_))
    (connection_array (differential (Graph.position u) x) (christoffel G x - christoffel G' x))
  ext v w
  simp only [leafHessian,ContinuousLinearMap.comp_apply,neg_apply,sub_apply,covariant_entry,
    ContinuousLinearMap.compL_apply,map_sub]
  ring

end Leaf

/-- A fixed square integrable tensor in a continuous bounded frame. -/
theorem frame_change (he : BoundedFrame e r b Λ) (hs : s ∈ Icc r b)
    {A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ} (hA : AEStronglyMeasurable A volume)
    (hA₂ : MemLp (fun x => arr₂ (A x)) 2 volume) :
    Tendsto (fun t => eLpNorm (fun x => frameArr (e t x) (A x) - frameArr (e s x) (A x)) 2 volume)
      (𝓝[Icc r b] s) (𝓝 0) := by
  have hI : ∀ᶠ t in 𝓝[Icc r b] s, t ∈ Icc r b := self_mem_nhdsWithin
  have hm {t : ℝ} (ht : t ∈ Icc r b) :
      AEStronglyMeasurable (fun x => frameArr (e t x) (A x)) volume :=
    frameArr_measurable (he.slice_continuous ht) hA
  refine tendsto_eLpNorm_zero two_ne_zero ENNReal.ofNat_ne_top (hA₂.norm.const_mul (Λ + Λ))
    (hI.mono fun t ht => (hm ht).sub (hm hs)) (hI.mono fun t ht => .of_forall fun x => ?_)
    (.of_forall fun x => ?_)
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he.bound t ht x _) (he.bound s hs x _))
  · have hf : Continuous fun y => frameArr y (A x) :=
      frameArr_continuous.comp (continuous_id.prodMk continuous_const)
    have ht := ((hf.tendsto _).comp (time_tendsto he.continuous hs x)).sub_const
      (frameArr (e s x) (A x))
    simpa using ht

section Slab

variable (h : LeafMetrics g r b Λ) (hL : metricSlope g r b < ⊤)
include h hL

/-- The connection terms of a fixed covector converge in `L²`. -/
theorem connection_tendsto (hs : s ∈ Icc r b) {p : Domain 3 → Domain 3 →L[ℝ] ℂ}
    (hp : MemLp (fun x => arr (p x)) 6 volume) :
    Tendsto (fun t => eLpNorm (fun x => ‖arr₂ (christoffel (g t) x - christoffel (g s) x)‖ *
      ‖arr (p x)‖) 2 volume) (𝓝[Icc r b] s) (𝓝 0) := by
  have hc : ContinuousOn (fun z : ℝ × Domain 3 => arr₂ (christoffel (g z.1) z.2))
      (Icc r b ×ˢ univ) := (arrE₂ 3 (Domain 3)).continuous.comp_continuousOn
    h.christoffel_continuous
  have hI : ∀ᶠ t in 𝓝[Icc r b] s, t ∈ Icc r b := self_mem_nhdsWithin
  have hm {t : ℝ} (ht : t ∈ Icc r b) : AEStronglyMeasurable
      (fun x => arr₂ (christoffel (g t) x)) (volume : Measure (Domain 3)) :=
    ((arrE₂ 3 (Domain 3)).continuous.comp
      (h.slice hL ht).christoffel_continuous).aestronglyMeasurable
  set K := ENNReal.ofReal (3 * Λ * (metricSlope g r b).toReal / 2)
  refine product_tendsto (M := K + K) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩) hp.norm (hI.mono fun t ht => ((hm ht).sub (hm hs)).norm)
    (hI.mono fun t ht => ?_) (fun R => ?_) fun x => ?_
  · rw [eLpNorm_norm]
    exact (eLpNorm_sub_le (hm ht) (hm hs) (by norm_num)).trans
      (add_le_add (h.slice hL ht).christoffel_three (h.slice hL hs).christoffel_three)
  · have hk : IsCompact (Icc r b ×ˢ Metric.closedBall (0 : Domain 3) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hc.mono (prod_mono le_rfl (subset_univ _)))
    refine ⟨C + C,hI.mono fun t ht x hx => ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : Domain 3) R := by simpa [Metric.mem_closedBall] using hx
    rw [norm_norm,arr₂_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hC (t,x) ⟨ht,hx'⟩) (hC (s,x) ⟨hs,hx'⟩))
  · have ht := ((time_tendsto hc hs x).sub_const (arr₂ (christoffel (g s) x))).norm
    simp only [arr₂_sub]
    simpa using ht

variable (he : BoundedFrame e r b Λ)
include he

/-- The array on the leaf is square integrable, with a bound uniform in time. -/
theorem pathArray_bound (ht : t ∈ Icc r b) (u : Graph η) : MemLp (pathArray g e t u) 2 volume ∧
    eLpNorm (pathArray g e t u) 2 volume ≤
      ENNReal.ofReal (Λ * (1 + 3 * Λ * (metricSlope g r b).toReal * S₃ / 2)) *
        ENNReal.ofReal ‖Graph.hessian u‖ :=
  leaf_bound (h.slice hL ht) (he.slice_continuous ht) (he.bound t ht) u

/-- The Hessian array of a fixed element is continuous in `L²`. -/
theorem fixed_tendsto (hs : s ∈ Icc r b) (u : Graph η) :
    Tendsto (fun t => eLpNorm (fun x => pathArray g e t u x - pathArray g e s u x) 2 volume)
      (𝓝[Icc r b] s) (𝓝 0) := by
  have hI : ∀ᶠ t in 𝓝[Icc r b] s, t ∈ Icc r b := self_mem_nhdsWithin
  have hp := (covector_six (graph_localH1 u) (differential_mem _) (second_mem _)).1
  obtain ⟨hA,hA₂⟩ := leafHessian_mem (h.slice hL hs) u
  have t₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Λ) (connection_tendsto h hL hs hp)
    (.inr ENNReal.ofReal_ne_top)
  have ht := t₁.add (frame_change he hs hA hA₂)
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) (hI.mono fun t ht => ?_)
  have hm := frameArr_measurable (he.slice_continuous ht) hA
  have hm' := frameArr_measurable (he.slice_continuous hs) hA
  have hn := frameArr_measurable (he.slice_continuous ht)
    ((leafHessian_mem (h.slice hL ht) u).1.sub hA)
  have hq : (fun x => pathArray g e t u x - pathArray g e s u x) =
      (fun x => frameArr (e t x) (leafHessian (g t) u x - leafHessian (g s) u x)) +
        fun x => frameArr (e t x) (leafHessian (g s) u x) -
          frameArr (e s x) (leafHessian (g s) u x) := by
    funext x
    rw [Pi.add_apply,frameArr_sub]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [hq]
  exact (eLpNorm_add_le hn (hm.sub hm') (by norm_num)).trans
    (add_le_add_left (metric_change (h.slice hL ht) (he.bound t ht) u) _)

/-- The Hessian array of a continuous path in `E_*` is strongly continuous in `L²(dx)`. -/
theorem path_continuous (u : C(Icc r b,Graph η)) : Continuous fun t : Icc r b =>
    (pathArray_bound h hL he t.2 (u t)).1.toLp (pathArray g e t (u t)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
  have hv : Tendsto (Subtype.val : Icc r b → ℝ) (𝓝 s) (𝓝[Icc r b] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto s,.of_forall Subtype.property⟩
  have t₁ := (fixed_tendsto h hL he s.2 (u s)).comp hv
  set K := ENNReal.ofReal (Λ * (1 + 3 * Λ * (metricSlope g r b).toReal * S₃ / 2))
  have t₂ : Tendsto (fun t : Icc r b => K * ENNReal.ofReal ‖u t - u s‖) (𝓝 s) (𝓝 0) := by
    have h₁ := ((u.continuous.tendsto s).sub_const (u s)).norm
    rw [sub_self,norm_zero] at h₁
    have h₂ := ENNReal.tendsto_ofReal h₁
    rw [ENNReal.ofReal_zero] at h₂
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h₂ (.inr ENNReal.ofReal_ne_top)
  have ht := t₂.add t₁
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun t => ?_
  have hb (w : Graph η) : ‖Graph.hessian w‖ ≤ ‖w‖ := by
    rw [Graph.norm_eq,add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _)
      (mul_nonneg η.2.1.le (norm_nonneg _)))
  have hm (t : Icc r b) (w : Graph η) := (pathArray_bound h hL he t.2 w).1
  have hs : pathArray g e t (u t) - pathArray g e s (u s) =ᵐ[volume]
      pathArray g e t (u t - u s) +
        fun x => pathArray g e t (u s) x - pathArray g e s (u s) x := by
    filter_upwards [pathArray_sub (g := g) (e := e) t (u t) (u s)] with x hx
    rw [Pi.add_apply,hx]
    exact (sub_add_sub_cancel _ _ _).symm
  dsimp only
  rw [eLpNorm_congr_ae hs]
  refine (eLpNorm_add_le (hm t _).1 ((hm t _).1.sub (hm s _).1) (by norm_num)).trans ?_
  refine add_le_add_left ((pathArray_bound h hL he t.2 _).2.trans (mul_le_mul_right ?_ K)) _
  exact ENNReal.ofReal_le_ofReal (hb _)

end Slab

end Curvature.Restart.Completed
