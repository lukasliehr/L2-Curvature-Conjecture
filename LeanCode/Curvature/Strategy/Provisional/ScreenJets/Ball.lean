import Curvature.Optical.PhaseSlab.SliceGradient
import Curvature.Strategy.Provisional.ScreenJets.Estimate

/-!
# The exterior fields on closed spatial balls

Lemma `st:fd152-3:screen-jets`, the local bounds. All outputs are jointly continuous in time,
position and angle up to the included caps. The time interval, a closed ball and the sphere are
compact and there are two signs. Only the smoothness of the data and `p ≠ 0` enter.
-/

open Finset Module Set Manifold IsManifold
open scoped ContDiff Manifold
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum Fields axis joint_diff joint_const joint_N)
open Initial.Cap (ordered)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign signs plus minus)
open Optical.PhaseSlab (joint_b joint_continuousOn joint_slab space)
open Time (Domain)

/-- The norm is at most the sum of the components. -/
theorem norm_le_components (v : Space) : ‖v‖ ≤ ∑ i, |v i| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,EuclideanSpace.basisFun_apply]
  simp

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign)

/-- Smooth functions of the position are jointly smooth. -/
theorem joint_position {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    (T.phase σ).JointFunction (fun p _ => f p.2) := fun χ hχ ψ hψ => by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  refine hf.comp_contDiffOn (h.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => ?_)
  obtain ⟨p,θ,-,hx,-,rfl⟩ := (T.phase σ).of_chart hq
  exact χ.map_source hx

theorem joint_lapse : (T.phase σ).JointFunction (fun p _ => T.slab.n p) :=
  fun _ hχ _ hψ => .lift ((T.phase σ).optics hχ hψ).smooth_n

/-- The component `X_i` of `X = nV`, written with the normal of the phase. -/
def velocityPart (i : Fin 3) (p : Event) (θ : Sphere) : ℝ :=
  T.slab.n p * diff (Domain.closedInterval T.pos) (fun q : Event => q.2 i) p ((T.phase σ).N p θ)

theorem joint_velocity (i : Fin 3) : (T.phase σ).JointFunction (velocityPart T σ i) :=
  fun χ hχ ψ hψ => (joint_lapse T σ χ hχ ψ hψ).mul
    (joint_diff (joint_position T σ (f := fun y => y i) (by fun_prop)) joint_N χ hχ ψ hψ)

/-- The component `∂_jX_i`. -/
def velocityJet (i j : Fin 3) (p : Event) (θ : Sphere) : ℝ :=
  diff (Domain.closedInterval T.pos) (fun q => velocityPart T σ i q θ) p (axis j)

theorem joint_velocityJet (i j : Fin 3) : (T.phase σ).JointFunction (velocityJet T σ i j) :=
  joint_diff (joint_velocity T σ i) (joint_const _)

variable {σ} (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

theorem velocityPart_eq (i : Fin 3) (x : Space) :
    velocityPart T σ i (t,x) θ = rayVelocity T σ θ (t,x) i := by
  have h := diff_space T ht x (joint_slab (joint_position T σ (f := fun y => y i) (by fun_prop))
    (mem_univ θ)) (g := fun y => y i) (fun _ => rfl) (T.V σ (t,x) θ)
  rw [velocityPart,T.phase_N (p := (t,x)) ht]
  refine congrArg (T.slab.n (t,x) * ·) (h.trans ?_)
  exact DFunLike.congr_fun (EuclideanSpace.proj i : Space →L[ℝ] ℝ).fderiv _

theorem velocityJet_eq (i j : Fin 3) (x : Space) : velocityJet T σ i j (t,x) θ =
    (fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x (axis j).2) i := by
  have hd := ((zeroth_contDiff T σ θ ht).differentiable (by simp) x).snd.snd.fst
  refine (diff_space T ht x (joint_slab (joint_velocity T σ i) (mem_univ θ))
    (g := fun y => rayVelocity T σ θ (t,y) i) (fun y => velocityPart_eq T θ ht i y) _).trans ?_
  exact DFunLike.congr_fun
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv _

/-- The array of `D_xX` in terms of the jointly smooth components. -/
theorem ordered_velocity_le (x : Space) : ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤
    2 * ∑ j, ∑ i, |velocityJet T σ i j (t,x) θ| := by
  refine (ordered_one_le _ x).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (norm_le_axes _).trans (Finset.sum_le_sum fun j _ => (norm_le_components _).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg abs (velocityJet_eq T θ ht i j x).symm

omit ht θ in
variable (σ) in
/-- The Cartesian length of the list of all fields is jointly continuous. -/
theorem cartesian_continuousOn (o : T.slab.Oriented) :
    ContinuousOn (fun q : Event × Sphere => (T.fields o σ).cartesian q.1 q.2)
      (space (Domain.closedInterval T.pos) Space ×ˢ univ) :=
  continuousOn_list_sum _ fun f hf => by
    have h (q : Event × Sphere) : frameLength axis (f.2 q.1 q.2) =
        √(∑ I : Fin f.1 → Fin 3, f.2 q.1 q.2 (axis ∘ I)^2) := by
      rw [← frameLength_sq,Real.sqrt_sq (frameLength_nonneg _ _)]
    simp only [h]
    exact (continuousOn_finsetSum _ fun I _ =>
      (joint_continuousOn (T.smooth_entries o σ f hf I)).pow 2).sqrt

omit ht in
/-- The speed is at most the sum of its jointly smooth components. -/
theorem velocity_le_parts (ht : t ∈ Icc 0 S) (x : Space) :
    ‖rayVelocity T σ θ (t,x)‖ ≤ ∑ i, |velocityPart T σ i (t,x) θ| :=
  (norm_le_components _).trans_eq
    (Finset.sum_congr rfl fun i _ => congrArg abs (velocityPart_eq T θ ht i x).symm)

omit ht θ in
/-- Jointly continuous functions are bounded on closed balls, uniformly in time and angle. -/
theorem exists_compact_bound {f : Event × Sphere → ℝ}
    (hf : ContinuousOn f (space (Domain.closedInterval T.pos) Space ×ˢ univ)) (c : Space)
    (R : ℝ) : ∃ C : ℝ, ∀ (θ : Sphere) {t : ℝ}, t ∈ Icc 0 S → ∀ x ∈ Metric.closedBall c R,
      f ((t,x),θ) ≤ C := by
  let K : Set (Event × Sphere) := (Icc 0 S ×ˢ Metric.closedBall c R) ×ˢ univ
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall c R)).prod isCompact_univ
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hf.mono fun q hq => ⟨⟨hq.1.1,mem_univ _⟩,mem_univ _⟩)
  exact ⟨C,fun θ t ht x hx => (le_abs_self _).trans (hC ((t,x),θ) ⟨⟨ht,hx⟩,mem_univ _⟩)⟩

omit ht θ in
variable (σ) in
private theorem speed_continuousOn : ContinuousOn
    (fun q : Event × Sphere => ∑ i, |velocityPart T σ i q.1 q.2|)
      (space (Domain.closedInterval T.pos) Space ×ˢ univ) :=
  continuousOn_finsetSum univ fun i _ => (joint_continuousOn (joint_velocity T σ i)).abs

omit ht θ in
variable (σ) in
private theorem jet_continuousOn : ContinuousOn
    (fun q : Event × Sphere => 2 * ∑ j, ∑ i, |velocityJet T σ i j q.1 q.2|)
      (space (Domain.closedInterval T.pos) Space ×ˢ univ) :=
  continuousOn_const.mul (continuousOn_finsetSum univ fun j _ => continuousOn_finsetSum univ
    fun i _ => (joint_continuousOn (joint_velocityJet T σ i j)).abs)

omit ht θ in
/-- The norms of `X = nV` through spatial order one are bounded on every closed ball, uniformly in
the sign, the angle and the time. -/
theorem exists_velocity_ball (c : Space) (R : ℝ) : ∃ M : ℝ, ∀ (σ : Sign) (θ : Sphere),
    ∀ t ∈ Icc 0 S, ∀ x ∈ Metric.closedBall c R,
      ‖rayVelocity T σ θ (t,x)‖ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ M := by
  choose C hC using fun σ => exists_compact_bound T
    ((speed_continuousOn T σ).add (jet_continuousOn T σ)) c R
  refine ⟨max (C plus) (C minus),fun σ θ t ht x hx => ?_⟩
  refine (add_le_add (velocity_le_parts T θ ht x) (ordered_velocity_le T θ ht x)).trans
    ((hC σ θ ht x hx).trans ?_)
  rcases signs σ with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

omit ht θ in
variable (σ) in
private theorem exists_sign_bound (o : T.slab.Oriented) (c : Space) (R : ℝ) : ∃ C : ℝ,
    ∀ (θ : Sphere) {t : ℝ}, t ∈ Icc 0 S → ∀ x ∈ Metric.closedBall c R,
      |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| + ‖rayVelocity T σ θ (t,x)‖ +
        ((T.fields o σ).cartesian (t,x) θ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖) ≤
          C := by
  have hb : ContinuousOn (fun q : Event × Sphere => (T.phase σ).b q.1 q.2)
      (space (Domain.closedInterval T.pos) Space ×ˢ univ) := joint_continuousOn joint_b
  have hb₀ (q : Event × Sphere) (hq : q ∈ space (Domain.closedInterval T.pos) Space ×ˢ univ) :
      (T.phase σ).b q.1 q.2 ≠ 0 := by
    rw [T.phase_b hq.1.1]
    exact (T.b_pos hq.1.1).ne'
  obtain ⟨C,hC⟩ := exists_compact_bound T (((hb.abs.add (hb.inv₀ hb₀).abs).add
    (speed_continuousOn T σ)).add ((cartesian_continuousOn T σ o).add (jet_continuousOn T σ))) c R
  refine ⟨C,fun θ t ht x hx => le_trans ?_ (hC θ ht x hx)⟩
  have h₁ : (T.phase σ).b (t,x) θ = T.b σ (t,x) θ := T.phase_b (p := (t,x)) ht
  refine add_le_add (add_le_add (le_of_eq ?_) (velocity_le_parts T θ ht x))
    (add_le_add_right (ordered_velocity_le T θ ht x) _)
  exact (congrArg (fun b => |b| + |b⁻¹|) h₁).symm

omit ht θ in
/-- On a closed ball all outputs are bounded uniformly in the sign, the angle and the time. The
bound depends on the datum and on the ball. The screen lengths obey the same bound with the factor
`Λ^{3/2}` wherever `g ≥ Λ⁻¹I`. -/
theorem exists_ball_bound (o : T.slab.Oriented) (c : Space) (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (σ : Sign) (θ : Sphere) {t : ℝ}, t ∈ Icc 0 S → ∀ x ∈ Metric.closedBall c R,
      |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| + ‖rayVelocity T σ θ (t,x)‖ +
        ((T.fields o σ).cartesian (t,x) θ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖) ≤
          C ∧
      ∀ {Λ : ℝ}, 1 ≤ Λ → (∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v) →
        (T.fields o σ).screen T.slab (t,x) θ ≤ √Λ^3 * C := by
  choose C hC using fun σ => exists_sign_bound T σ o c R
  have hm (σ : Sign) : C σ ≤ max 1 (max (C plus) (C minus)) := by
    rcases signs σ with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max 1 (max (C plus) (C minus)),le_max_left _ _,fun σ θ t ht x hx => ?_⟩
  have h := (hC σ θ ht x hx).trans (hm σ)
  refine ⟨h,fun hΛ hg => ?_⟩
  refine (screen_total_le T o σ θ ht hΛ hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ h
  have := norm_nonneg (ordered 1 (fun y => rayVelocity T σ θ (t,y)) x)
  linarith [abs_nonneg (T.b σ (t,x) θ),abs_nonneg (T.b σ (t,x) θ)⁻¹,
    norm_nonneg (rayVelocity T σ θ (t,x))]

end Curvature.Strategy.Provisional.ScreenJets
