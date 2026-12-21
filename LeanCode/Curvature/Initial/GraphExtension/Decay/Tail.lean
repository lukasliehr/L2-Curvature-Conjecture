import Curvature.Initial.GraphExtension.Core
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Rapid convergence to a constant on the end of the strip

For `st:fd067-1:graph-extension` the threshold radius may depend
on the derivative and power under consideration. Compactness
restores the full estimate at the end of the argument. This lets
us invoke smooth calculus just at the flat limiting values.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Decay
open Parabolic.Graph (Label Plane)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (box)

def Tail (b : ℝ) (p : Label → Prop) : Prop :=
  ∃ R : ℝ, ∀ w ∈ box b, R < ‖w.2‖ → p w

variable {b : ℝ} {p q : Label → Prop}

theorem Tail.mono (h : Tail b p) (e : ∀ w, p w → q w) : Tail b q :=
  ⟨h.choose,fun w hw hr => e w (h.choose_spec w hw hr)⟩

theorem Tail.and (h : Tail b p) (g : Tail b q) : Tail b (fun w => p w ∧ q w) :=
  ⟨max h.choose g.choose,fun w hw hr => ⟨h.choose_spec w hw ((le_max_left _ _).trans_lt hr),
    g.choose_spec w hw ((le_max_right _ _).trans_lt hr)⟩⟩

theorem Tail.on_box (h : ∀ w ∈ box b, p w) : Tail b p := ⟨0,fun w hw _ => h w hw⟩

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : Label → V} {x : V} {g : Label → F} {y : F}

structure Base (b : ℝ) (f : Label → V) (x : V) : Prop where
  smooth : Tail b (fun w => ContDiffAt ℝ 1 f w)
  small : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Tail b
    (fun w => ‖f w - x‖ ≤ C * power (-(m:ℝ)) w.2)

namespace Base

theorem congr (h : Base b f x) (he : Tail b (fun w => f' =ᶠ[𝓝 w] f)) :
    Base b f' x where
  smooth := (h.smooth.and he).mono fun _ e => e.1.congr_of_eventuallyEq e.2
  small m := by
    obtain ⟨C,hC,hc⟩ := h.small m
    exact ⟨C,hC,(hc.and he).mono fun _ e => by rw [e.2.eq_of_nhds]; exact e.1⟩

theorem pair (h : Base b f x) (k : Base b g y) :
    Base b (fun w => (f w,g w)) (x,y) where
  smooth := (h.smooth.and k.smooth).mono fun _ a => a.1.prodMk a.2
  small m := by
    obtain ⟨C,hC,hc⟩ := h.small m
    obtain ⟨D,hD,hd⟩ := k.small m
    refine ⟨C+D,add_nonneg hC hD,(hc.and hd).mono fun w a => ?_⟩
    rw [add_mul,Prod.norm_def]
    exact max_le (a.1.trans (le_add_of_nonneg_right (mul_nonneg hD (power_pos _ _).le)))
      (a.2.trans (le_add_of_nonneg_left (mul_nonneg hC (power_pos _ _).le)))

theorem near (h : Base b f x) {U : Set V} (hu : U ∈ 𝓝 x) :
    Tail b (fun w => f w ∈ U) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨C,hC,R,hR⟩ := h.small 1
  refine ⟨max R (C/ε),fun w hw ht => he (mem_ball.mpr ?_)⟩
  have hh := hR w hw ((le_max_left _ _).trans_lt ht)
  rw [dist_eq_norm]
  refine hh.trans_lt ?_
  rw [power,Nat.cast_one,Real.rpow_neg (Parabolic.Continuation.Weight.pos _).le,
    Real.rpow_one,← div_eq_mul_inv,div_lt_iff₀ (Parabolic.Continuation.Weight.pos _)]
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp (((le_max_right _ _).trans_lt ht).trans_le
    (Parabolic.Continuation.Weight.norm_le _))

theorem map (h : Base b f x) {φ : V → F} (hφ : ContDiffAt ℝ 1 φ x) :
    Base b (φ ∘ f) (φ x) where
  smooth := (h.smooth.and (h.near (hφ.eventually (by simp)))).mono
    fun w a => ContDiffAt.comp w a.2 a.1
  small m := by
    obtain ⟨K,U,hU,hk⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨C,hC,hc⟩ := h.small m
    refine ⟨K*C,by positivity,((h.near hU).and hc).mono fun w a => ?_⟩
    have hh := hk.dist_le_mul (f w) a.1 x (mem_of_mem_nhds hU)
    rw [dist_eq_norm,dist_eq_norm] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left a.2 K.coe_nonneg)

theorem global (h : Base b f 0) (hc : ContinuousOn f (box b)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b, ‖f w‖ ≤ C * power (-(m:ℝ)) w.2 := by
  obtain ⟨C,hC,R,hR⟩ := h.small m
  let S := Continuity.times b ×ˢ closedBall (0 : Plane) R
  have hk : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hh : ContinuousOn (fun w : Label => power m w.2 * ‖f w‖) S :=
    ((Parabolic.Continuation.Weight.smooth _).continuous.comp continuous_snd).continuousOn.mul
      ((hc.mono (fun _ hw => ⟨hw.1,mem_univ _⟩)).norm)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hh
  refine ⟨max C D,hC.trans (le_max_left _ _),fun w hw => ?_⟩
  by_cases hr : R < ‖w.2‖
  · have hh' := hR w hw hr
    simp only [sub_zero] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (power_pos _ _).le)
  · have he := (le_abs_self _).trans (hD w ⟨hw.1,mem_closedBall_zero_iff.mpr (le_of_not_gt hr)⟩)
    rw [power,Real.rpow_neg (Parabolic.Continuation.Weight.pos _).le,← div_eq_mul_inv]
    exact (le_div_iff₀' (power_pos _ _)).mpr (he.trans (le_max_right _ _))

end Base
end Curvature.Initial.GraphExtension.Decay
