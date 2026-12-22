import Curvature.Optical.Planar.Bands.Time
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strong derivatives from moving test pairings

In step 3 of `st:fd113-1:graph-pair` both the frozen input and the
test may first be taken smooth and compactly supported. Subtract the
linear term at the **endpoint** of the increment and use the mean
value inequality on the segment. This leaves an estimate on two
continuous functions of the input and test, so density suffices.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {s : ℝ} {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scalar_increment (t r : Time s) {δ ε : ℝ}
    (hr : dist r t < δ) (f g : Time s → ℂ) (z : ℂ)
    (hd : ∀ a : Time s, HasDerivWithinAt (extend f) (g a) (Icc 0 s) a)
    (hb : ∀ a : Time s, dist a t < δ → ‖g a - z‖ ≤ ε) :
    ‖f r - f t - (r.val - t.val) • z‖ ≤ ε * ‖r.val - t.val‖ := by
  let J := Metric.ball t.val δ ∩ Icc 0 s
  have htJ : t.val ∈ J := ⟨Metric.mem_ball_self (dist_nonneg.trans_lt hr),t.property⟩
  have hrJ : r.val ∈ J := ⟨hr,r.property⟩
  have he (u : ℝ) (hu : u ∈ J) : HasDerivWithinAt
      (fun x => extend f x - (x - t.val) • z) (extend g u - z) J u := by
    have hl := ((hasDerivAt_id u).sub_const t.val).smul_const z
    rw [one_smul] at hl
    rw [show extend g u = g ⟨u,hu.2⟩ from extend_mem g ⟨u,hu.2⟩]
    exact ((hd ⟨u,hu.2⟩).mono inter_subset_right).sub hl.hasDerivWithinAt
  have H := ((convex_ball t.val δ).inter (convex_Icc 0 s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => extend g u - z) he (fun u hu => by
      rw [show extend g u = g ⟨u,hu.2⟩ from extend_mem g ⟨u,hu.2⟩]
      exact hb ⟨u,hu.2⟩ hu.1) htJ hrJ
  simpa only [extend_mem,sub_self,zero_smul,sub_zero,sub_right_comm (f r) _ (f t)] using H

/-- At the frozen input only the increment is prescribed. Approximants
need not give zero pairing at the base time. -/
theorem strong_derivative (t : Time s) (U : Time s → E) (v : E) (p : V)
    (T : Time s → E →L[ℝ] V →L[ℝ] ℂ)
    (F : Time s → V → V →L[ℝ] ℂ) (D : Time s → V → V → ℂ)
    {S : Set V} (dense : Dense S)
    (hl : ∀ r x, ‖x‖ ≤ 8 * ‖T r x‖)
    (hc : ∀ r, Continuous (F r))
    (hf : ∀ r, F r p = T r (U r - U t))
    (hd : ∀ w ∈ S, ∀ φ ∈ S, ∀ a : Time s,
      HasDerivWithinAt (extend fun b => F b w φ) (D a w φ) (Icc 0 s) a)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : (Time s × V) × Time s in 𝓝 ((t,p),t),
      ∀ φ, ‖D z.1.1 z.1.2 φ - T z.2 v φ‖ ≤ ε * ‖φ‖) :
    HasDerivWithinAt (extend U) v (Icc 0 s) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (hb (ε/8) (by positivity))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t.val hδ)]
    with x hx hxt
  let r : Time s := ⟨x,hx⟩
  have hr : dist r t < δ := hxt
  let y := U r - U t - (r.val - t.val) • v
  have ht : F t p = 0 := by rw [hf,sub_self,map_zero]
  have hφ (φ : V) (hφ : φ ∈ S) : ‖T r y φ‖ ≤ ε/8 * ‖r.val - t.val‖ * ‖φ‖ := by
    let B (w : V) := F r w φ - F t w φ - (r.val - t.val) • T r v φ
    have hB : Continuous B :=
      (((hc r).clm_apply continuous_const).sub
        ((hc t).clm_apply continuous_const)).sub continuous_const
    have hlim : ‖B p‖ ≤ ε/8 * ‖φ‖ * ‖r.val - t.val‖ := by
      apply le_of_tendsto_of_frequently (hB.norm.tendsto p)
      refine ((mem_closure_iff_frequently.mp (dense p)).and_eventually
        (Metric.ball_mem_nhds p hδ : ∀ᶠ w in 𝓝 p, w ∈ Metric.ball p δ)).mono ?_
      rintro w ⟨hw,hw'⟩
      exact scalar_increment t r hr (fun b => F b w φ) (fun b => D b w φ) (T r v φ)
        (hd w hw φ hφ) fun a ha =>
          H (y := ((a,w),r)) (by
            rw [Prod.dist_eq,Prod.dist_eq]
            exact max_lt (max_lt ha hw') hr) φ
    unfold B at hlim
    rw [ht,zero_apply,sub_zero,hf,mul_right_comm] at hlim
    simpa only [y,map_sub,map_smul,sub_apply,
      smul_apply] using hlim
  have hall : ∀ φ, ‖T r y φ‖ ≤ ε/8 * ‖r.val - t.val‖ * ‖φ‖ := by
    intro φ
    exact (isClosed_le (T r y).continuous.norm
      (continuous_const.mul continuous_norm)).closure_eq.subset
        (closure_mono (show S ⊆ {w | ‖T r y w‖ ≤ ε/8 * ‖r.val - t.val‖ * ‖w‖}
          from fun w hw => hφ w hw) (dense φ))
  have hy := (hl r y).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hall) (by norm_num))
  rw [extend_mem,show extend U x = U r from extend_mem U r]
  exact hy.trans_eq (by change 8 * (ε/8 * ‖x - t.val‖) = ε * ‖x - t.val‖; ring)

end Curvature.Optical.Bootstrap.GraphPair
