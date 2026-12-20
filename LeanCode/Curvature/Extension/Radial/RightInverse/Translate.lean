import Curvature.Extension.Radial.Homogeneous
import Curvature.Calculus.Products
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth translations in the uniform norm

For `sc:ce-radial:momentum-right-inverse`, the translated angular cutoffs
vary smoothly in the Banach space of bounded continuous functions. At
each order a global bound on the next derivative controls increments,
and a bound two orders higher gives a uniform quadratic remainder.
-/

open Filter Set Metric
open scoped ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial
open Calculus

namespace Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem derivative_bounded (hb : BoundedJets f univ) :
    BoundedJets (fderiv ℝ f) univ := by
  obtain ⟨A, hA⟩ := hb
  refine ⟨fun n => A (n + 1), fun n x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hA _ _ hx

/-- Bounded uncurried functions of a spatial point and a direction,
curried first in the direction. -/
def flip (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X →ᵇ (X →L[ℝ] E)) →L[ℝ] X →L[ℝ] X →ᵇ E := by
  let L : (X →ᵇ (X →L[ℝ] E)) →ₗ[ℝ] X →ₗ[ℝ] X →ᵇ E :=
    { toFun := fun A =>
        { toFun := fun v => (ContinuousLinearMap.apply ℝ E v).compLeftContinuousBounded X A
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp }
      map_add' := fun A B => by ext; simp
      map_smul' := fun c A => by ext; simp }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := X →ᵇ (X →L[ℝ] E))
    (F := X) (G := X →ᵇ E) L 1 fun A v => BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro x
  rw [one_mul]
  exact ((A x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg v))

theorem value_bound (hb : BoundedJets f univ) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨A, hA⟩ := hb
  exact ⟨A 0, fun x => (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := x)).symm.trans_le
    (hA _ _ (mem_univ _))⟩

def shift (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) (h : X) : X →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (x + h))
    (hf.continuous.comp (continuous_id.add continuous_const)) (value_bound hb).choose
    (fun x => (value_bound hb).choose_spec (x + h))

@[simp] theorem shift_apply (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) (h x : X) :
    shift hf hb h x = f (x + h) := rfl

theorem derivative_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by simp)

theorem increment (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨A, hA⟩ := value_bound (derivative_bounded hb)
  refine ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => (hA z).trans (le_max_left _ _)) (mem_univ x) (mem_univ y)

theorem remainder (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x v, ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ C * ‖v‖ * ‖v‖ := by
  obtain ⟨A, hA, h⟩ := increment (derivative_smooth hf) (derivative_bounded hb)
  refine ⟨A, hA, fun x v => ?_⟩
  have he : x + v ∈ closedBall x ‖v‖ := by simp [mem_closedBall, dist_eq_norm]
  have hb' (z : X) (hz : z ∈ closedBall x ‖v‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ A * ‖v‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (h x z).trans (mul_le_mul_of_nonneg_left hz hA.le)
  simpa only [add_sub_cancel_left] using
    (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf.differentiable (by simp) z) hb'
      (mem_closedBall_self (norm_nonneg _)) he

theorem hasDeriv (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) (h : X) :
    HasFDerivAt (shift hf hb)
      (flip E (shift (derivative_smooth hf) (derivative_bounded hb) h)) h := by
  obtain ⟨A, hA, hr⟩ := remainder hf hb
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds (0 : X) (div_pos hc hA)] with v hv
  have hv' : A * ‖v‖ ≤ c := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hA).mp (by simpa [mem_ball] using hv)).le
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  change ‖f (x + (h + v)) - f (x + h) - fderiv ℝ f (x + h) v‖ ≤ c * ‖v‖
  rw [← add_assoc]
  exact (hr _ v).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))

private theorem shift_finite (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) (n : ℕ) :
    ContDiff ℝ n (shift hf hb) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (shift hf hb) from
      fun h => (hasDeriv hf hb h).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun h => (hasDeriv hf hb h).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (shift hf hb) =
        (flip E) ∘ shift (derivative_smooth hf) (derivative_bounded hb) from
      funext fun h => (hasDeriv hf hb h).fderiv]
    exact (flip E).contDiff.comp (ih (derivative_smooth hf) (derivative_bounded hb))

theorem shift_smooth (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) :
    ContDiff ℝ ∞ (shift hf hb) := contDiff_infty.mpr (shift_finite hf hb)

theorem shift_iterated (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ)
    (n : ℕ) (h x : X) (v : Fin n → X) :
    iteratedFDeriv ℝ n (shift hf hb) h v x = iteratedFDeriv ℝ n f (x + h) v := by
  let L : (X →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
  have he := L.iteratedFDeriv_comp_left ((shift_smooth hf hb).contDiffAt (x := h))
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  change iteratedFDeriv ℝ n (fun z => f (x + z)) h = _ at he
  rw [iteratedFDeriv_comp_add_left] at he
  rw [he]
  rfl

theorem shift_jet_bound (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ)
    (n : ℕ) {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (h : X) :
    ‖iteratedFDeriv ℝ n (shift hf hb) h‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun v =>
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  rw [shift_iterated]
  exact ((iteratedFDeriv ℝ n f (x + h)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end Translate

theorem theta_bounded (χ : Transition) (d : Dir) : BoundedJets (theta χ d) univ := by
  choose A _ hA using theta_derivative_bound χ d
  exact ⟨A, fun n x _ => hA n x⟩

def shifted (χ : Transition) (d : Dir) : X → X →ᵇ ℝ :=
  Translate.shift (theta_smooth χ d) (theta_bounded χ d)

@[simp] theorem shifted_apply (χ : Transition) (d : Dir) (h x : X) :
    shifted χ d h x = theta χ d (x + h) := rfl

theorem shifted_smooth (χ : Transition) (d : Dir) : ContDiff ℝ ∞ (shifted χ d) :=
  Translate.shift_smooth _ _

theorem shifted_iterated (χ : Transition) (d : Dir) (n : ℕ) (h x : X) (v : Fin n → X) :
    iteratedFDeriv ℝ n (shifted χ d) h v x = iteratedFDeriv ℝ n (theta χ d) (x + h) v :=
  Translate.shift_iterated _ _ n h x v

theorem shifted_uniform (χ : Transition) :
    ∃ A : ℕ → ℝ, ∀ n : ℕ, 0 < A n ∧ ∀ (d : Dir) (h : X),
      ‖iteratedFDeriv ℝ n (shifted χ d) h‖ ≤ A n := by
  choose A hA h using uniform_theta_derivative_bound χ
  exact ⟨A, fun n => ⟨hA n, fun d => Translate.shift_jet_bound _ _ n (hA n).le (h n d)⟩⟩

theorem shifted_bounded (χ : Transition) (d : Dir) : BoundedJets (shifted χ d) univ := by
  obtain ⟨A, hA⟩ := shifted_uniform χ
  exact ⟨A, fun n h _ => (hA n).2 d h⟩

end Curvature.Extension.Radial
