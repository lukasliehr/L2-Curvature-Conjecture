import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Sobolev.Multinomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The spatial and jet directions of a substitution

For Lemma 20.9 use derivative words for the induction. Sorted
words give the mixed multi-indices in the defining seminorm.
Derivatives in a spatial coordinate vanish on the exterior,
including at the fixed point used for subtracting the constant.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

abbrev X := Domain 2
abbrev Z := Domain 3
abbrev Slot := Fin 2 ⊕ Fin 3

def dir : Slot → X × Z
  | .inl i => (axis i,0)
  | .inr i => (0,axis i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : X × Z → E} {y₀ y₁ : X} {r ρ A : ℝ} {m n : ℕ}

def der (i : Slot) (G : X × Z → E) (w : X × Z) := fderiv ℝ G w (dir i)

def Exterior (G : X × Z → E) (y₀ y₁ : X) (r : ℝ) :=
  ∀ y, r < ‖y-y₀‖ → ∀ z, G (y,z) = G (y₁,z)

def Bound (G : X × Z → E) (n : ℕ) (ρ A : ℝ) :=
  ∀ l : List Slot, l.length ≤ n → ∀ y z, ‖z‖ ≤ ρ →
    ‖directional (l.map dir) G (y,z)‖ ≤ A

theorem der_smooth (hG : ContDiff ℝ ∞ G) (i : Slot) : ContDiff ℝ ∞ (der i G) :=
  (hG.fderiv_right (by simp)).clm_apply contDiff_const

theorem Bound.mono (h : Bound G n ρ A) (hn : m ≤ n) : Bound G m ρ A :=
  fun l hl => h l (hl.trans hn)

theorem Bound.value (h : Bound G n ρ A) (y : X) (z : Z) (hz : ‖z‖ ≤ ρ) :
    ‖G (y,z)‖ ≤ A := h [] (Nat.zero_le _) y z hz

theorem append_der (l : List Slot) (i : Slot) (G : X × Z → E) :
    directional ((l ++ [i]).map dir) G = directional (l.map dir) (der i G) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append,List.map_cons,directional,ih]

theorem Bound.deriv (h : Bound G (n+1) ρ A) (i : Slot) :
    Bound (der i G) n ρ A := by
  intro l hl y z hz
  rw [← append_der]
  exact h _ (by simp [hl]) _ _ hz

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Exterior.eventual (h : Exterior G y₀ y₁ r) {y : X} (hy : r < ‖y-y₀‖) (z : Z) :
    G =ᶠ[𝓝 (y,z)] fun w => G (y₁,w.2) := by
  have hc : Continuous (fun w : X × Z => ‖w.1-y₀‖) := by fun_prop
  have hh : ∀ᶠ w : X × Z in 𝓝 (y,z), r < ‖w.1-y₀‖ :=
    (hc.tendsto (y,z)).eventually (lt_mem_nhds hy)
  filter_upwards [hh] with w hw using h w.1 hw w.2

theorem Exterior.formula (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G)
    {y : X} (hy : r < ‖y-y₀‖) (i : Slot) (z : Z) :
    der i G (y,z) = fderiv ℝ G (y₁,z) (0,(dir i).2) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) y₁ (y,z)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ))
  have he := ((hG.differentiable (by simp) _).hasFDerivAt.comp (y,z) hd)
  exact DFunLike.congr_fun ((h.eventual hy z).fderiv_eq.trans he.fderiv) _

theorem Exterior.deriv (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G)
    (he : r < ‖y₁-y₀‖) (i : Slot) : Exterior (der i G) y₀ y₁ r :=
  fun _ hy z => (h.formula hG hy i z).trans (h.formula hG he i z).symm

theorem Exterior.zero (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G)
    (he : r < ‖y₁-y₀‖) (i : Fin 2) (z : Z) : der (.inl i) G (y₁,z) = 0 :=
  (h.formula hG he _ z).trans (map_zero _)

theorem Bound.lipschitz (h : Bound G (n+1) ρ A) (hG : ContDiff ℝ ∞ G)
    (y : X) {z w : Z} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖G (y,z) - G (y,w)‖ ≤ 3*A*‖z-w‖ := by
  let f := fun u : Z => G (y,u)
  have he (u : Z) := (hG.differentiable (by simp) (y,u)).hasFDerivAt.comp u
    ((hasFDerivAt_const (𝕜 := ℝ) y u).prodMk (hasFDerivAt_id u))
  have ha := (norm_nonneg _).trans (h.value y z hz)
  refine (convex_closedBall (0:Z) ρ).norm_image_sub_le_of_norm_fderiv_le (f := f)
    (fun u _ => (he u).differentiableAt) ?_ (mem_closedBall_zero_iff.mpr hw)
      (mem_closedBall_zero_iff.mpr hz)
  intro u hu
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hh (i : Fin 3) : ‖fderiv ℝ f u (axis i)‖ ≤ A := by
    have eq : fderiv ℝ f u (axis i) = der (.inr i) G (y,u) :=
      DFunLike.congr_fun (he u).fderiv _
    rw [eq]
    exact (h.deriv _).value y u (mem_closedBall_zero_iff.mp hu)
  calc
    ‖fderiv ℝ f u v‖ = ‖∑ i, v i • fderiv ℝ f u (axis i)‖ := by
      have hh' := congrArg (fderiv ℝ f u) (Sobolev.sum_coord_axis v)
      simp only [map_sum,map_smul] at hh'
      exact congrArg norm hh'.symm
    _ ≤ ∑ _i : Fin 3, ‖v‖ * A :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (hh i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

end Curvature.Parabolic.Composition
