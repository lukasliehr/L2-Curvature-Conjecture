import Curvature.Parabolic.Continuation.Parameters
import Curvature.Measure.Mollifier.Weak

/-!
# Uniform sixth-order data for the restart grid

For `st:fd023-1:restart-windows` only the centre solution enters
the order-six trace bound. For ambient derivatives use a compact
parameter neighbourhood and the common exterior identity.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane Ambient Field)
open Sobolev (Domain Hs axis directional MultiIndex indices)

set_option maxHeartbeats 450000
variable {d : ℕ}

private theorem smooth_word {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set A} (ho : IsOpen S)
    {g : A → Ambient → E} (hg : ContDiffOn ℝ ∞ (fun w : A × Ambient => g w.1 w.2)
      (S ×ˢ univ)) (l : List Ambient) :
    ContDiffOn ℝ ∞ (fun w : A × Ambient => directional l (g w.1) w.2) (S ×ˢ univ) := by
  induction l with
  | nil => exact hg
  | cons v l ih =>
    have hop := ho.prod (isOpen_univ (X := Ambient))
    refine ((ih.fderiv_of_isOpen hop (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0:A),v)))).congr ?_
    rintro ⟨p,x⟩ hx
    have hd := (ih.contDiffAt (hop.mem_nhds hx)).differentiableAt (by simp)
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv v

private theorem exterior_zero {g : Field} {R : ℝ} (hg : ∀ x, R < ‖x‖ → g x = 0)
    (m : MultiIndex 3) {x : Ambient} (hx : R < ‖x‖) : Mixed.derivs axis m g x = 0 := by
  have he : g =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono hg
  rw [Mixed.derivs,(Sobolev.directional_congr he _).eq_of_nhds]
  suffices hh : ∀ l : List Ambient, directional l (fun _ => (0 : RicciCoordinates.Mat 3)) =
      (fun _ => 0) by rw [hh]
  intro l
  induction l with
  | nil => rfl
  | cons v l ih => simp [directional,ih]

variable (p : Parameters d) {K : Set (Domain d)}

theorem entry_bound (hK : IsCompact K) (hsub : K ⊆ p.Λ) (m : MultiIndex 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ K, ∀ x, Graph.entry (p.g l) (p.k l) m x ≤ B := by
  have hg := smooth_word p.isOpen (g := fun l x => p.g l x - 1)
    (p.smooth.fst.sub contDiffOn_const) ((Mixed.word m).map axis)
  have hk := smooth_word p.isOpen (g := p.k) p.smooth.snd ((Mixed.word m).map axis)
  have hc : ContinuousOn (fun z : Domain d × Ambient => Graph.entry (p.g z.1) (p.k z.1) m z.2)
      (K ×ˢ closedBall 0 p.R) :=
    (hg.continuousOn.norm.add hk.continuousOn.norm).mono (prod_mono hsub (subset_univ _))
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,fun l hl x => ?_⟩
  rcases le_or_gt ‖x‖ p.R with hx|hx
  · exact (le_abs_self _).trans ((hC (l,x) ⟨hl,mem_closedBall_zero_iff.mpr hx⟩).trans
      (le_max_left _ _))
  · have hd := (p.data l (hsub hl)).exterior
    rw [Graph.entry,exterior_zero (fun y hy => sub_eq_zero.mpr (hd y hy).1) m hx,
      exterior_zero (fun y hy => (hd y hy).2) m hx,norm_zero,add_zero]
    exact le_max_right _ _

theorem size_bound (hK : IsCompact K) (hsub : K ⊆ p.Λ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l ∈ K, Graph.size 6 (p.g l) (p.k l) ≤ M := by
  choose B hB hb using entry_bound p hK hsub
  exact ⟨∑ m ∈ indices 3 6, B m,Finset.sum_nonneg fun m _ => hB m,
    fun l hl => Finset.sum_le_sum fun m _ => ciSup_le (hb m l hl)⟩

theorem local_bound (l : p.Λ) :
    ∃ U : Set (Domain d), IsOpen U ∧ l.val ∈ U ∧ U ⊆ p.Λ ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, Graph.size 6 (p.g z) (p.k z) ≤ M := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (p.isOpen.mem_nhds l.property)
  obtain ⟨M,hm,hM⟩ := size_bound p (isCompact_closedBall _ _) hsub
  exact ⟨ball l.val r,isOpen_ball,mem_ball_self hr,ball_subset_closedBall.trans hsub,
    M,hm,fun z hz => hM _ (ball_subset_closedBall hz)⟩

def budget (l : p.Λ) : ℝ := 1 + sSup ((fun s => ‖p.order 6 l s‖) '' p.interval)

theorem margin (l : p.Λ) {t : ℝ} (ht : t ∈ p.interval) : ‖p.order 6 l t‖ < budget p l := by
  have hc := (isCompact_Icc.image_of_continuousOn (p.time_smooth 6 l).continuousOn.norm)
  exact (le_csSup hc.bddAbove (mem_image_of_mem _ ht)).trans_lt (lt_add_of_pos_left _ zero_lt_one)

theorem budget_pos (l : p.Λ) : 0 < budget p l :=
  (norm_nonneg _).trans_lt (margin p l (left_mem_Icc.mpr p.span.le))

end Curvature.Parabolic.Continuation.Windows
