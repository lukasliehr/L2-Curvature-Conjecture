import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth families of bounded continuous functions

For `st:a19-massive-shear:differentiation`. A family of functions whose derivatives in a parameter
are continuous in the remaining variable, and bounded uniformly in it, is smooth as a map into the
bounded continuous functions. The second derivative controls the remainder of the first order
expansion, so neither compactness nor decay in the remaining variable is used.
-/

open Filter Set
open scoped ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Z]

/-- Exchange of the point and the direction in a bounded family of linear maps. -/
def exchange (P Z V : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : (Z →ᵇ (P →L[ℝ] V)) →L[ℝ] P →L[ℝ] (Z →ᵇ V) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun g p => (ContinuousLinearMap.apply ℝ V p).compLeftContinuousBounded Z g)
    (fun _ _ _ => by ext; rfl) (fun _ _ _ => by ext; rfl)
    (fun g p q => by ext z; exact map_add (g z) p q)
    (fun c g p => by ext z; exact map_smul (g z) c p)) 1 fun g p => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z => ?_
      exact ((g z).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) (norm_nonneg p))

theorem exchange_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Z →ᵇ (P →L[ℝ] V)) (p : P) (z : Z) : exchange P Z V g p z = g z p := rfl

/-- All derivatives in the parameter are continuous in the point and bounded uniformly in it. -/
structure Tame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (O : Set P) (G : P → Z → V) :
    Prop where
  smooth : ∀ z, ContDiffOn ℝ ∞ (fun p => G p z) O
  continuous : ∀ n : ℕ, ∀ p ∈ O, Continuous fun z => iteratedFDeriv ℝ n (fun p => G p z) p
  bound : ∀ n : ℕ, ∀ p ∈ O, ∃ C : ℝ, ∀ᶠ q in 𝓝 p, ∀ z,
    ‖iteratedFDeriv ℝ n (fun p => G p z) q‖ ≤ C

namespace Tame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set P} {G : P → Z → V}

theorem gradient (h : Tame O G) (hO : IsOpen O) :
    Tame O fun p z => fderiv ℝ (fun p => G p z) p where
  smooth z := (h.smooth z).fderiv_of_isOpen hO (by simp)
  continuous n p hp := by
    have h₁ := (continuousMultilinearCurryRightEquiv' ℝ n P V).continuous.comp
      (h.continuous (n+1) p hp)
    refine h₁.congr fun z => ?_
    change continuousMultilinearCurryRightEquiv' ℝ n P V (iteratedFDeriv ℝ (n+1) _ p) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  bound n p hp := by
    obtain ⟨C,hC⟩ := h.bound (n+1) p hp
    exact ⟨C,hC.mono fun q hq z => norm_iteratedFDeriv_fderiv.trans_le (hq z)⟩

theorem value (h : Tame O G) {p : P} (hp : p ∈ O) : Continuous (G p) :=
  ((continuousMultilinearCurryFin0 ℝ P V).continuous.comp (h.continuous 0 p hp)).congr fun z => by
    simp [iteratedFDeriv_zero_eq_comp]

theorem value_bound (h : Tame O G) {p : P} (hp : p ∈ O) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 p, ∀ z, ‖G q z‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bound 0 p hp
  refine ⟨C,hC.mono fun q hq z => ?_⟩
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun p => G p z)]
  exact hq z

open Classical in
/-- The family as a map into the bounded continuous functions. -/
def family (h : Tame O G) (p : P) : Z →ᵇ V :=
  if hp : p ∈ O then BoundedContinuousFunction.ofNormedAddCommGroup (G p) (h.value hp)
    (h.value_bound hp).choose fun z => (h.value_bound hp).choose_spec.self_of_nhds z else 0

theorem family_apply (h : Tame O G) {p : P} (hp : p ∈ O) (z : Z) : h.family p z = G p z := by
  rw [family,dif_pos hp]
  rfl

/-- The derivative of the family is the family of the derivatives. -/
theorem hasFDerivAt (h : Tame O G) (hO : IsOpen O) {g : P → Z →ᵇ V}
    (hg : ∀ p ∈ O, ∀ z, g p z = G p z) {p : P} (hp : p ∈ O) :
    HasFDerivAt g (exchange P Z V ((h.gradient hO).family p)) p := by
  obtain ⟨C,hC⟩ := ((h.gradient hO).gradient hO).value_bound hp
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hC.and (hO.mem_nhds hp))
  have hC₀ : 0 ≤ |C| := abs_nonneg C
  have hz (z : Z) (q : P) (hq : q ∈ Metric.ball p δ) :
      ‖G q z - G p z - fderiv ℝ (fun p => G p z) p (q-p)‖ ≤ |C| * ‖q-p‖ * ‖q-p‖ := by
    have hs : Metric.closedBall p ‖q-p‖ ⊆ Metric.ball p δ := by
      refine Metric.closedBall_subset_ball ?_
      rwa [Metric.mem_ball,dist_eq_norm] at hq
    have hd (r : P) (hr : r ∈ Metric.ball p δ) :
        ContDiffAt ℝ ∞ (fun p => G p z) r := (h.smooth z).contDiffAt (hO.mem_nhds (hb r hr).2)
    have h₁ (r : P) (hr : r ∈ Metric.closedBall p ‖q-p‖) :
        ‖fderiv ℝ (fun p => G p z) r - fderiv ℝ (fun p => G p z) p‖ ≤ |C| * ‖q-p‖ := by
      have h₂ := (convex_closedBall p ‖q-p‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fderiv ℝ fun p => G p z) (C := |C|)
        (fun x hx => ((hd x (hs hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
        (fun x hx => ((hb x (hs hx)).1 z).trans (le_abs_self C))
        (Metric.mem_closedBall_self (norm_nonneg _)) hr
      refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      rwa [Metric.mem_closedBall,dist_eq_norm] at hr
    exact (convex_closedBall p ‖q-p‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun x hx => (hd x (hs hx)).differentiableAt (by simp)) h₁
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall,dist_eq_norm])
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have hr : 0 < min δ (c / (|C|+1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  have h₁ : q ∈ Metric.ball p δ := Metric.ball_subset_ball (min_le_left _ _) hq
  have h₂ : ‖q-p‖ ≤ c / (|C|+1) := by
    rw [Metric.mem_ball,dist_eq_norm] at hq
    exact (hq.trans_le (min_le_right _ _)).le
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z => ?_
  change ‖g q z - g p z - (h.gradient hO).family p z (q-p)‖ ≤ _
  rw [hg q (hb q h₁).2,hg p hp,(h.gradient hO).family_apply hp]
  refine (hz z q h₁).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h₂ hC₀).trans ?_
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

private theorem finite (hO : IsOpen O) (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : P → Z → V} (_ : Tame O G) {g : P → Z →ᵇ V}
    (_ : ∀ p ∈ O, ∀ z, g p z = G p z), ContDiffOn ℝ n g O := by
  induction n with
  | zero =>
    intro V _ _ G h g hg
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun p hp => (h.hasFDerivAt hO hg hp).continuousAt.continuousWithinAt
  | succ n ih =>
    intro V _ _ G h g hg
    rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun p hp => (h.hasFDerivAt hO hg hp).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have h₁ := (exchange P Z V).contDiff.comp_contDiffOn
      (ih (h.gradient hO) (g := (h.gradient hO).family) fun p hp z =>
        (h.gradient hO).family_apply hp z)
    exact h₁.congr fun p hp => (h.hasFDerivAt hO hg hp).fderiv

/-- A tame family is smooth into the bounded continuous functions. -/
theorem contDiffOn (h : Tame O G) (hO : IsOpen O) {g : P → Z →ᵇ V}
    (hg : ∀ p ∈ O, ∀ z, g p z = G p z) : ContDiffOn ℝ ∞ g O :=
  contDiffOn_infty.mpr fun n => finite hO n h hg

end Tame

end Curvature.Optical.MassiveShear.Differentiation
