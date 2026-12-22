import Curvature.Optical.Massive.Lists.Norm
import Curvature.Sharp.FrameComparison.Adjoint
import Curvature.Heat.Parameter

/-!
# Weighted L² paths for the moving heat blocks

Step 2 of `st:fd112-2:blocks`. The time parameter ranges over the
closed interval. Uniform bounds and approximation by compact tests
permit both density multipliers on every continuous input path.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp (X)
open Sharp.Frame (Leaf ListSpace multiply multiply_ae)
open Heat.Parameter (Time Lists Joint testClass testClass_ae)
open Sobolev (L2Class)

variable {I E : Type*} [TopologicalSpace I] [NormedAddCommGroup E]
    {K : ℝ} {r : ℕ} {L : I → Leaf K}

theorem continuous_limit {u : I → E} {v : ℕ → I → E}
    (hv : ∀ n, Continuous (v n)) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n t, ‖u t - v n t‖ ≤ d n) : Continuous u := by
  have he : TendstoUniformly v u atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_eq_norm]
    exact (h n t).trans_lt hn
  exact he.continuous (Eventually.of_forall hv).frequently

theorem compact_L2 [InnerProductSpace ℝ E] {f : I → X → E}
    (hf : Continuous (Function.uncurry f)) {C : Set X} (hC : IsCompact C)
    (hz : ∀ t x, x ∉ C → f t x = 0)
    (u : I → L2Class 2 E) (hu : ∀ t, ⇑(u t) =ᵐ[volume] f t) :
    Continuous u := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let F (s : I) (x : X) := ‖f s x - f t x‖ ^ 2
  have he (s : I) : ‖u s - u t‖^2 = ∫ x, F s x := by
    rw [Sums.square]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u s) (u t),hu s,hu t] with x hx hs ht
    rw [hx,Pi.sub_apply,hs,ht]
  have ht : Continuous (f t) := hf.comp (.prodMk_right t)
  have hc : Continuous (fun s => ∫ x, F s x) := by
    refine continuousOn_univ.mp (continuousOn_integral_of_compact_support hC
      ((hf.sub (ht.comp continuous_snd)).norm.pow 2).continuousOn ?_)
    intro s x _ hx
    simp [F,hz s x hx,hz t x hx]
  simp_rw [← he] at hc
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      Real.sqrt_zero] using (hc.tendsto t).sqrt)

theorem multiplier_path (L : I → Leaf K) {m : I → X → ℝ}
    (hm : ∀ t, MemLp (m t) ⊤ volume) (hc : Continuous (Function.uncurry m))
    {B : ℝ} (hb : ∀ t x, ‖m t x‖ ≤ B) {u : I → Lists r} (hu : Continuous u) :
    Continuous (fun t => multiply (hm t) (u t)) := by
  let T (t : I) : Lists r →L[ℝ] Lists r := multiply (hm t)
  have bound (t : I) (v : Lists r) : ‖T t v‖ ≤ B * ‖v‖ := by
    have hB := (norm_nonneg _).trans (hb t 0)
    have h : eLpNorm (T t v) 2 volume ≤ ENNReal.ofReal B * eLpNorm v 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
      filter_upwards [multiply_ae (hm t) v] with x hx
      rw [show T t v x = _ from hx,norm_smul]
      exact mul_le_mul_of_nonneg_right (hb t x) (norm_nonneg _)
    rw [Lp.norm_def,Lp.norm_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).2.ne) h).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB])
  have test (f : Leaf.Test r) : Continuous (fun t => T t (testClass f)) := by
    refine compact_L2 (f := fun t x => m t x • f x)
      (hc.smul (f.contDiff.continuous.comp continuous_snd)) f.hasCompactSupport ?_ _ ?_
    · intro t x hx
      rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
    · intro t
      filter_upwards [multiply_ae (hm t) (testClass f),testClass_ae f] with x hx he
      exact hx.trans (congrArg (m t x • ·) he)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have fixed : Continuous (fun s => T s (u t)) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (Heat.Parameter.testClass_dense (L t) r (u t))
    choose f he using hv
    have hf : Tendsto (fun n => testClass (f n)) atTop (𝓝 (u t)) :=
      ht.congr (fun n => (he n).symm)
    have h := (hf.const_sub (u t)).norm.const_mul B
    rw [sub_self,norm_zero,mul_zero] at h
    refine continuous_limit (fun n => test (f n)) h fun n s => ?_
    rw [← map_sub]
    exact bound s _
  have small : Tendsto (fun s => T s (u s - u t)) (𝓝 t) (𝓝 0) := by
    have h := ((hu.tendsto t).sub_const (u t)).norm.const_mul B
    rw [sub_self,norm_zero,mul_zero] at h
    exact squeeze_zero_norm (fun s => bound s _) h
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add,T] using small.add (fixed.tendsto t)

theorem density_path (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)
    {u : I → Lists r} (hu : Continuous u) :
    Continuous (fun t => multiply (L t).density_mem (u t)) :=
  multiplier_path L (m := fun t => (L t).P.ρ) (fun t => (L t).density_mem) h.density
    (B := K) (fun t x =>
      (Real.norm_of_nonneg ((L t).P.density_pos x).le).trans_le ((L t).P.density x).2) hu

variable (P : Leaf K)

theorem sqrt_bound (x : X) : ‖√(P.P.ρ x)‖ ≤ √K :=
  (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (P.P.density x).2)

theorem sqrt_mem : MemLp (fun x => √(P.P.ρ x)) ⊤ volume :=
  ⟨P.P.density_smooth.continuous.sqrt.aestronglyMeasurable,
    (eLpNormEssSup_le_of_ae_bound (.of_forall (sqrt_bound P))).trans_lt
      ENNReal.ofReal_lt_top⟩

def weight (r : ℕ) : Lists r →L[ℝ] Lists r := multiply (sqrt_mem P)

theorem weight_ae (v : Lists r) :
    ⇑(weight P r v) =ᵐ[volume] fun x => √(P.P.ρ x) • v x :=
  multiply_ae (sqrt_mem P) v

theorem weight_norm (v : Lists r) : ‖weight P r v‖ = ‖(P.read r).symm v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sums.square,Sums.square,P.weighted_integral]
  refine integral_congr_ae ?_
  filter_upwards [weight_ae P v,P.P.ae_iff.mp (P.unread_ae r v)] with x hw hr
  rw [hw,hr,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (P.P.density_pos x).le]

theorem weight_path (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)
    {u : I → Lists r} (hu : Continuous u) :
    Continuous (fun t => weight (L t) r (u t)) :=
  multiplier_path L (m := fun t x => √((L t).P.ρ x)) (fun t => sqrt_mem (L t))
    h.density.sqrt (fun t => sqrt_bound (L t)) hu

end Curvature.Optical.Massive.MovingForm
