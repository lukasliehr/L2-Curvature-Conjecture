import Curvature.Wave.FinitePropagation
import Curvature.Wave.Normal.CompactWave

/-!
# The dual problem on a cone

The terminal problem in `st:fd160-1:cone-wave`. For a smooth source with compact support in the
open cone the wave equation is solved with zero data at the last time. The first-order system is
interpolated with the identity off a neighbourhood of the support cone, so its speed is at most c
everywhere, and the energy estimate on cones confines the solution to a smaller closed cone. There
the interpolated system is the original one.
-/

open Filter Matrix Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal

namespace NormalMetric

section Cut

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set (Point 3)} (hW : IsOpen W) {u : Point 3 → E} (hu : ContDiffOn ℝ ∞ u (part a b W))
  {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {p : Point 3} (hp : p ∈ part a b W)
include hW hu hχ hp

/-- The operator `ρ□` on the product with a function of time. -/
theorem flow_cut : N.flow (fun q => χ q.1 • u q) p = χ p.1 • N.flow u p -
    (N.μ p * deriv χ p.1) • timeD a b u p -
      timeD a b (fun q => (N.μ q * deriv χ q.1) • u q) p := by
  have hab := N.lt
  have h₁ : ContDiffOn ℝ ∞ (fun q : Point 3 => χ q.1) (part a b W) :=
    (hχ.comp contDiff_fst).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun q : Point 3 => deriv χ q.1) (part a b W) :=
    ((contDiff_infty_iff_deriv.mp hχ).2.comp contDiff_fst).contDiffOn
  have hμ : ContDiffOn ℝ ∞ N.μ (part a b W) := N.smooth_μ.mono inter_subset_left
  have hh (i j : Fin 3) : ContDiffOn ℝ ∞ (fun q => N.h q i j) (part a b W) :=
    (N.smooth_h i j).mono inter_subset_left
  have d {f : Point 3 → ℝ} (hf : ContDiffOn ℝ ∞ f (part a b W)) :
      DifferentiableOn ℝ f (part a b W) := hf.differentiableOn (by simp)
  have e {f : Point 3 → E} (hf : ContDiffOn ℝ ∞ f (part a b W)) :
      DifferentiableOn ℝ f (part a b W) := hf.differentiableOn (by simp)
  have hz (j : Fin 3) (q : Point 3) : dx (fun q : Point 3 => χ q.1) j q = 0 := by
    change deriv (fun _ : ℝ => χ q.1) 0 = 0
    exact deriv_const _ _
  have hx (j : Fin 3) {q : Point 3} (hq : q ∈ part a b W) :
      dx (fun q => χ q.1 • u q) j q = χ q.1 • dx u j q := by
    rw [dx_smul hW hq (d h₁) (e hu) j]
    rw [hz j q,zero_smul,add_zero]
  have ht {q : Point 3} (hq : q ∈ part a b W) : timeD a b (fun q : Point 3 => χ q.1) q =
      deriv χ q.1 :=
    ((hχ.differentiable (by simp) q.1).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab _ hq.1.1)
  have hs (i : Fin 3) : ContDiffOn ℝ ∞ (fun q => ∑ j, N.h q i j • dx u j q) (part a b W) :=
    ContDiffOn.sum fun j _ => (hh i j).smul (smooth_dx hab hW hu j)
  have e₁ (i : Fin 3) : dx (fun q => ∑ j, N.h q i j • dx (fun q => χ q.1 • u q) j q) i p =
      χ p.1 • dx (fun q => ∑ j, N.h q i j • dx u j q) i p := by
    rw [dx_congr hW hp (g := fun q => χ q.1 • ∑ j, N.h q i j • dx u j q) (fun q hq => ?_) i,
      dx_smul hW hp (d h₁) (e (hs i)) i]
    · rw [hz i p,zero_smul,add_zero]
    · change (∑ j, N.h q i j • dx (fun q => χ q.1 • u q) j q) = χ q.1 • ∑ j, N.h q i j • dx u j q
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hx j hq,smul_comm]
  have hm : ContDiffOn ℝ ∞ (fun q => (N.μ q * deriv χ q.1) • u q) (part a b W) :=
    (hμ.mul h₂).smul hu
  have hn : ContDiffOn ℝ ∞ (fun q => N.μ q • timeD a b u q) (part a b W) :=
    hμ.smul (smooth_timeD hab hW hu)
  have hk : ContDiffOn ℝ ∞ (fun q => (-χ q.1) • (N.μ q • timeD a b u q)) (part a b W) :=
    h₁.neg.smul hn
  have e₂ : timeD a b (fun q => N.μ q • timeD a b (fun q => χ q.1 • u q) q) p =
      timeD a b (fun q => (N.μ q * deriv χ q.1) • u q) p + ((N.μ p * deriv χ p.1) •
        timeD a b u p + χ p.1 • timeD a b (fun q => N.μ q • timeD a b u q) p) := by
    rw [timeD_congr hW hp (g := fun q => (N.μ q * deriv χ q.1) • u q -
      (-χ q.1) • (N.μ q • timeD a b u q)) fun q hq => ?_]
    · refine (timeD_sub hab hW (e hm) (e hk) hp).trans ?_
      rw [timeD_smul hab hW hp (d h₁.neg) (e hn)]
      have : timeD a b (fun q : Point 3 => -χ q.1) p = -deriv χ p.1 :=
        ((hχ.differentiable (by simp) p.1).hasDerivAt.neg.hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc hab _ hp.1.1)
      rw [this]
      module
    · rw [timeD_smul hab hW hq (d h₁) (e hu),ht hq]
      module
  unfold flow
  rw [Finset.sum_congr rfl fun i _ => e₁ i,e₂,← Finset.smul_sum]
  module

end Cut

section Dual

variable {l R c Λ : ℝ} (N : NormalMetric 0 l Λ) {x₀ : Eucl 3}

/-- The terminal value problem with a source supported in a closed subcone. -/
theorem dual_solution (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Eucl 3, ‖w‖ = 1 →
      N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp) ≤ c)
    {f : Point 3 → ℝ} (hf : ContDiff ℝ ∞ f) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hf₀ : ∀ p, f p ≠ 0 → p.1 ≤ l - η ∧ ‖p.2 - x₀‖ + c * p.1 ≤ R - 3 * δ) :
    ∃ ψ : Point 3 → ℝ, ContDiffOn ℝ ∞ ψ (strip 0 l) ∧ (∀ p ∈ strip 0 l, N.wave ψ p = f p) ∧
      ∀ p ∈ strip 0 l, ψ p ≠ 0 → p.1 ≤ l - η ∧ ‖p.2 - x₀‖ + c * p.1 ≤ R - 2 * δ := by
  have hl := N.lt
  have h0 : (0:ℝ) ∈ Icc 0 l := left_mem_Icc.mpr hl.le
  have h : TimeMap 0 l 0 l l (-1) :=
    ⟨hl,by norm_num,fun q hq => ⟨by linarith [hq.2],by linarith [hq.1]⟩⟩
  have h' : TimeMap 0 l 0 l (-(-1 * l)) (-1) :=
    ⟨hl,by norm_num,fun q hq => ⟨by linarith [hq.2],by linarith [hq.1]⟩⟩
  set M := N.pull h with hM
  -- the cutoff
  let g : Point 3 → ℝ := fun p => ‖p.2 - x₀‖ + c * p.1
  have hg : Continuous g := by fun_prop
  let K : Set (Point 3) := (Icc 0 l ×ˢ closedBall x₀ R) ∩ {p | g p ≤ R - δ}
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le hg continuous_const)
  obtain ⟨χ₀,hχ₀,hcs,hχ₁,hχK,hχs⟩ := smooth_compact_cutoff (U := {p | g p < R})
    (isOpen_lt hg continuous_const) hK fun p hp => by
      have : g p ≤ R - δ := hp.2
      change g p < R
      linarith
  obtain ⟨r,hr⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  let χ : Point 3 → ℝ := χ₀ ∘ tau l (-1)
  have hχ : ContDiffOn ℝ ∞ χ (strip 0 l) := (hχ₀.comp tau_smooth).contDiffOn
  have hb := M.extended_bounded (χ := χ) (r := r + 1) hχ (fun p _ => hχ₁ _) fun p _ hx => by
    by_contra hm
    have h₁ := hr (subset_tsupport χ₀ (show tau l (-1) p ∈ Function.support χ₀ from hm))
    rw [mem_closedBall_zero_iff] at h₁
    have h₂ : ‖p.2‖ ≤ r := (norm_snd_le (tau l (-1) p)).trans h₁
    linarith
  -- the speed of the interpolated system
  have hspeed : ∀ p ∈ strip 0 l, (M.system.extend χ).SpeedAt c p := by
    intro p hp
    by_cases h₀ : χ p = 0
    · obtain ⟨e₀,e₁,-⟩ := (System.extension (S := M.system) (χ := χ) (D := ∅) (lam := 0) (Λ := 0)
        (v := 0) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ h => h.elim)
        fun _ h => h.elim).2.2 p h₀
      refine ⟨hc.le,fun w _ ξ => ?_⟩
      simp only [e₀,e₁]
      simpa using mul_nonneg hc.le (sq_nonneg ‖ξ‖)
    · have hq : tau l (-1) p ∈ cone l R c x₀ := by
        refine mem_cone_iff.mpr ⟨h.maps _ hp.1,mem_ball.mpr ?_⟩
        have : g (tau l (-1) p) < R := hχs (subset_tsupport _ h₀)
        rw [dist_eq_norm]
        change ‖p.2 - x₀‖ + c * (l + -1 * p.1) < R at this
        change ‖p.2 - x₀‖ < R - c * (l + -1 * p.1)
        linarith
      have hv : M.system.SpeedAt c p := M.speedAt hp fun w hw => hs _ hq w hw
      exact hv.extend (hχ₁ _)
  -- the solution of the interpolated system
  have hfs : ContDiffOn ℝ ∞ (f ∘ tau l (-1)) (strip 0 l) :=
    (hf.comp tau_smooth).contDiffOn
  have hG : ContDiffOn ℝ ∞ (M.forceOf (f ∘ tau l (-1))) (slab l) := by
    rw [← strip_slab]
    have h := M.smooth_forceOf (W := univ) (F := f ∘ tau l (-1)) (hfs.mono inter_subset_left)
    exact h.mono fun p hp => ⟨hp,mem_univ _⟩
  have hG₀ : ∀ p, f (tau l (-1) p) = 0 → M.forceOf (f ∘ tau l (-1)) p = 0 := by
    intro p hp
    ext i
    refine Fin.cases rfl (fun i => Fin.cases ?_ (fun _ => rfl) i) i
    change -(M.ρ p * f (tau l (-1) p)) = 0
    rw [hp,mul_zero,neg_zero]
  obtain ⟨U,hU,hS,hi,-,-⟩ := hb.euclidean_smooth (r := ‖x₀‖ + |R| + 1) (a := fun _ => 0)
    contDiff_const hG (fun _ _ => rfl) fun t ht x hx => hG₀ _ (by
      by_contra hne
      have h₁ := (hf₀ _ hne).2
      have h₂ : 0 ≤ c * (tau l (-1) ((t,x) : Point 3)).1 := mul_nonneg hc.le (h.maps t ht).1
      have h₃ : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add _ _
      change ‖x - x₀‖ + _ ≤ _ at h₁
      linarith [le_abs_self R])
  -- the cone comparison
  have hvan : ∀ (x : Eucl 3) (r : ℝ), 0 < r → (∀ p ∈ cone l r c x, f (tau l (-1) p) = 0) →
      ∀ p ∈ cone l r c x, U p = 0 := by
    intro x r hr₀ hz
    have hD : closedCone l r c x ⊆ slab l := fun q hq => hq.1
    exact cone_vanishes hb.regularOn hr₀ hc.le hD hb.positive hb.order
      (fun p hp => hb.coercive p (hD hp)) (fun p hp => hspeed p (by rw [strip_slab]; exact hD hp))
      hG.continuousOn (Regular.of_smooth hl hU) hS (fun p hp => hG₀ p (hz p hp)) fun x _ => hi x
  have hU₁ : ∀ p ∈ strip 0 l, p.1 < η → U p = 0 := by
    intro p hp hpη
    refine hvan p.2 (c * η) (by positivity) (fun q hq => ?_) p (mem_cone_iff.mpr ⟨hp.1,?_⟩)
    · by_contra hne
      have h₁ : l + -1 * q.1 ≤ l - η := (hf₀ _ hne).1
      have h₂ := (dist_nonneg).trans_lt (mem_ball.mp (mem_cone_iff.mp hq).2)
      have h₃ := mul_le_mul_of_nonneg_left (show η ≤ q.1 by linarith) hc.le
      linarith
    · refine mem_ball_self ?_
      have := mul_lt_mul_of_pos_left hpη hc
      linarith
  let W : Set (Point 3) := {p | R - 2 * δ < g (tau l (-1) p)}
  have hW : IsOpen W := isOpen_lt continuous_const (hg.comp tau_smooth.continuous)
  have hU₂ : ∀ p ∈ part 0 l W, U p = 0 := by
    intro p hp
    have hpW : R - 2 * δ < ‖p.2 - x₀‖ + c * (l + -1 * p.1) := hp.2
    have hp₀ := mul_nonneg hc.le hp.1.1.1
    refine hvan p.2 (c * p.1 + δ / 2) (by linarith) (fun q hq => ?_) p
      (mem_cone_iff.mpr ⟨hp.1.1,mem_ball_self (by linarith)⟩)
    by_contra hne
    have h₁ : ‖q.2 - x₀‖ + c * (l + -1 * q.1) ≤ R - 3 * δ := (hf₀ _ hne).2
    have h₂ : ‖q.2 - p.2‖ < c * p.1 + δ / 2 - c * q.1 := by
      have := mem_ball.mp (mem_cone_iff.mp hq).2
      rwa [dist_eq_norm] at this
    have h₃ : ‖p.2 - x₀‖ ≤ ‖q.2 - p.2‖ + ‖q.2 - x₀‖ := by
      rw [← norm_neg (q.2 - p.2),neg_sub]
      simpa using norm_add_le (p.2 - q.2) (q.2 - x₀)
    linarith
  -- the original system
  have hS' := M.solves_of_extended hW hS (fun p hp hx => hχK ⟨⟨h.maps _ hp.1,?_⟩,?_⟩) hU₂
    fun p hp => hG₀ p (by
      by_contra hne
      have h₁ : g (tau l (-1) p) ≤ R - 3 * δ := (hf₀ _ hne).2
      have h₂ : R - 2 * δ < g (tau l (-1) p) := hp.2
      linarith)
  rotate_left
  · have h₁ : g (tau l (-1) p) ≤ R - 2 * δ := not_lt.mp hx
    have h₂ : 0 ≤ c * (tau l (-1) p).1 := mul_nonneg hc.le (h.maps _ hp.1).1
    rw [mem_closedBall,dist_eq_norm]
    change ‖(tau l (-1) p).2 - x₀‖ + _ ≤ _ at h₁
    linarith
  · have h₁ : g (tau l (-1) p) ≤ R - 2 * δ := not_lt.mp hx
    change g (tau l (-1) p) ≤ R - δ
    linarith
  have hU' : ContDiffOn ℝ ∞ U (part 0 l univ) := hU.mono fun p hp => hp.1.1
  obtain ⟨-,he⟩ := M.wave_of_system isOpen_univ hU' hS' fun p hp => ⟨Icc 0 l,ordConnected_Icc,
    hp.1.1,fun t ht => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩,0,h0,fun k => by
      have hd : dx (fun q => U q 0) k (0,p.2) = 0 := by
        unfold dx
        simp only [hi]
        exact deriv_const _ _
      rw [hd,hi]
      rfl⟩
  -- back to the original time
  let u : Point 3 → ℝ := fun q => U q 0
  have hu : ContDiffOn ℝ ∞ u (strip 0 l) := by
    rw [strip_slab]
    exact (EuclideanSpace.proj (0 : Fin 5) : Eucl 5 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  let ψ : Point 3 → ℝ := fun p => u (tau (-(-1 * l)) (-1) p)
  have hψ : ContDiffOn ℝ ∞ ψ (strip 0 l) := h'.smooth_strip hu
  have hb' : (fun q => ψ (tau l (-1) q)) = u := funext fun q => congrArg u (tau_inv' h.sign q)
  refine ⟨ψ,hψ,fun p hp => ?_,fun p hp hne => ?_⟩
  · have hq : tau (-(-1 * l)) (-1) p ∈ strip 0 l := ⟨h'.maps _ hp.1,mem_univ _⟩
    have hw := N.pull_wave h isOpen_univ (hψ.mono inter_subset_left)
      (p := tau (-(-1 * l)) (-1) p) ⟨hq,mem_univ _⟩
    rw [hb',tau_inv h.sign] at hw
    have h₁ := he _ ⟨hq,mem_univ _⟩
    change M.wave u _ = f (tau l (-1) (tau (-(-1 * l)) (-1) p)) at h₁
    rw [tau_inv h.sign] at h₁
    exact hw.symm.trans h₁
  · have hq : tau (-(-1 * l)) (-1) p ∈ strip 0 l := ⟨h'.maps _ hp.1,mem_univ _⟩
    have hU₀ : U (tau (-(-1 * l)) (-1) p) ≠ 0 := fun h => hne (by
      change U (tau (-(-1 * l)) (-1) p) 0 = 0
      rw [h]
      rfl)
    constructor
    · by_contra hlt
      refine hU₀ (hU₁ _ hq ?_)
      change -(-1 * l) + -1 * p.1 < η
      linarith [not_le.mp hlt]
    · by_contra hlt
      refine hU₀ (hU₂ _ ⟨hq,?_⟩)
      change R - 2 * δ < g (tau l (-1) (tau (-(-1 * l)) (-1) p))
      rw [tau_inv h.sign]
      exact not_le.mp hlt

end Dual
end NormalMetric
end Curvature.Wave.Normal
