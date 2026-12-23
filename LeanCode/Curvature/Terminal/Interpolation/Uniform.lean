import Curvature.Harmonic.FirstDifference.Interpolation
import Curvature.Restart.BallSupremum
import Curvature.Sobolev.Ball
import Curvature.Terminal.Derivatives

/-!
# Uniform endpoint estimates on large balls

For `st:terminal-all:interpolation`. The extension constants of the
unit cutoff contain only negative powers of the radius. On balls of
radius at least one the constants at radius one therefore suffice.
At first order the ordered and the multi-index norm coincide.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Interpolation

open Extension.Ball.Density (CartesianData OrderedData Hessian)
open Extension.Classical (Word toIndex sum_word_bounds)
open Harmonic (X)
open Restart.BallSupremum (cartesian H_sq Q_le)
open Sobolev.Ball (region size Q χ M₀)
open Weighted (unweightedNorm MemSobolev JetIndex Region vol)

/-- A scalar function which is smooth on a neighbourhood of the closed ball. -/
def Near (ρ : ℝ) (u : X → ℝ) : Prop :=
  ∃ U : Set X, IsOpen U ∧ closedBall (0:X) ρ ⊆ U ∧ ContDiffOn ℝ ∞ u U

variable {Ω : Region} {f : X → ℝ} {U : Weighted.Index → X → ℝ}
    {G : X → Sobolev.Gradient 3 ℝ} {T : X → Hessian 3 ℝ} {ρ : ℝ}

theorem Near.mem (hf : Near ρ f) (m : ℕ) : MemSobolev (Weighted.ball ρ) m f := by
  obtain ⟨U,ho,hu,hs⟩ := hf
  exact mem_scalar ho hu hs m

theorem ball_subset {V : Set X} (h : closedBall (0:X) ρ ⊆ V) :
    (Weighted.ball ρ : Set X) ⊆ V :=
  ((ball_eq ρ).le.trans ball_subset_closedBall).trans h

theorem Near.smooth (hf : Near ρ f) (m : ℕ) : ContDiffOn ℝ m f (Weighted.ball ρ) := by
  obtain ⟨U,_,hu,hs⟩ := hf
  exact (hs.mono (ball_subset hu)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)

theorem Near.directional (hf : Near ρ f) (l : List X) : Near ρ (Sobolev.directional l f) := by
  obtain ⟨U,ho,hu,hs⟩ := hf
  refine ⟨U,ho,hu,contDiffOn_infty.mpr fun n => ?_⟩
  exact Sobolev.directional_contDiffOn (j := n + l.length) (k := n) (vs := l) ho
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl

theorem ball_region (ρ : ℝ) : Weighted.ball ρ = region 0 ρ :=
  TopologicalSpace.Opens.ext (ball_eq ρ)

/-- At first order each word is its own multi-index. -/
theorem first_quadratic (hu : CartesianData Ω 1 2 f U) (h : OrderedData Ω 1 2 f G T) :
    Q Ω 1 f G T = (unweightedNorm Ω 1 f).toReal := by
  let a (α : JetIndex 1) := ENNReal.ofReal (size Ω (U α.val) ^ 2)
  have he (α : JetIndex 1) : a α ≠ ⊤ := ENNReal.ofReal_ne_top
  have h₁ := (sum_word_bounds a).1
  have h₂ := (sum_word_bounds a).2
  rw [Nat.factorial_one,Nat.cast_one,one_mul] at h₂
  have hs := congrArg ENNReal.toReal (le_antisymm h₂ h₁)
  rw [ENNReal.toReal_sum (fun σ _ => he (toIndex σ)),
    ENNReal.toReal_sum (fun α _ => he α)] at hs
  simp only [a,ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  refine (pow_left_inj₀ (Sobolev.Ball.Q_nonneg _ _ _ _ _) ENNReal.toReal_nonneg two_ne_zero).mp ?_
  rw [Sobolev.Ball.Q_words h hu (by norm_num),H_sq hu]
  exact hs

theorem first_constant (h : 1 ≤ ρ) : χ.M₁ ρ 2 ≤ χ.M₁ 1 2 := by
  have hd := Extension.Ball.Density.distortion_pos 3 2
  have ha := χ.A₁_nonneg
  have hr := div_le_self ha h
  simp only [Extension.Ball.Density.Cutoff.M₁,div_one]
  gcongr

theorem second_constant (h : 1 ≤ ρ) : χ.M₂ ρ 2 ≤ χ.M₂ 1 2 := by
  have hd := Extension.Ball.Density.distortion_pos 3 2
  have ha := χ.A₁_nonneg
  have hr := div_le_self (show 0 ≤ 5*χ.A₁ + 18*((3:ℕ):ℝ) by positivity) h
  have hs := div_le_self χ.A₂_nonneg (one_le_pow₀ (n := 2) h)
  simp only [Extension.Ball.Density.Cutoff.M₂,div_one,one_pow]
  gcongr

def sixConstant : ℝ := Sobolev.S₃ * Sobolev.Ball.B 1
def supConstant : ℝ := Restart.BallSupremum.constant 1
def stepConstant : ℝ := M₀ * Sobolev.Ball.A 1 * Real.sqrt 2

theorem sixConstant_nonneg : 0 ≤ sixConstant :=
  mul_nonneg Sobolev.S₃_pos.le (Sobolev.Ball.B_pos one_pos).le

theorem supConstant_nonneg : 0 ≤ supConstant := Restart.BallSupremum.constant_nonneg one_pos

theorem stepConstant_nonneg : 0 ≤ stepConstant :=
  mul_nonneg (mul_nonneg Sobolev.Ball.M₀_pos.le (Sobolev.Ball.A_pos one_pos).le)
    (Real.sqrt_nonneg _)

/-- The sixth power norm on every ball of radius at least one. -/
theorem six_le (h : 1 ≤ ρ) (hf : MemSobolev (Weighted.ball ρ) 1 f) :
    MemLp f 6 (vol (Weighted.ball ρ)) ∧ (eLpNorm f 6 (vol (Weighted.ball ρ))).toReal ≤
      sixConstant * (unweightedNorm (Weighted.ball ρ) 1 f).toReal := by
  have hr : 0 < ρ := one_pos.trans_le h
  rw [ball_region] at hf ⊢
  have hu := cartesian hf
  obtain ⟨G,T,ho⟩ := hu.ordered
  obtain ⟨hm,hb⟩ := Sobolev.Ball.six hr ho
  refine ⟨hm,?_⟩
  have hq := Sobolev.Ball.Q_nonneg 1 (region 0 ρ) f G T
  have hB : Sobolev.Ball.B ρ ≤ Sobolev.Ball.B 1 :=
    mul_le_mul_of_nonneg_left (first_constant h) (Real.sqrt_nonneg _)
  have hn : 0 ≤ Sobolev.S₃ * Sobolev.Ball.B ρ * Q (region 0 ρ) 1 f G T :=
    mul_nonneg (mul_nonneg Sobolev.S₃_pos.le (Sobolev.Ball.B_pos hr).le) hq
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans ?_
  rw [ENNReal.toReal_ofReal hn,first_quadratic hu ho]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB Sobolev.S₃_pos.le)
    ENNReal.toReal_nonneg

/-- The supremum of a continuous function on every ball of radius at least one. -/
theorem sup_le (h : 1 ≤ ρ) (hf : MemSobolev (Weighted.ball ρ) 2 f)
    (hc : ContinuousOn f (Weighted.ball ρ)) {x : X} (hx : x ∈ Weighted.ball ρ) :
    ‖f x‖ ≤ supConstant * (unweightedNorm (Weighted.ball ρ) 2 f).toReal := by
  have hb := Restart.BallSupremum.pointwise (c := 0) (R := ρ) (one_pos.trans_le h) hf hc
    (ball_eq ρ).ge ((ball_eq ρ).le hx)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  exact mul_le_mul_of_nonneg_left (second_constant h)
    (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))

/-- Interpolation between the orders zero and two. -/
theorem step_le (h : 1 ≤ ρ) (hf : MemSobolev (Weighted.ball ρ) 2 f) :
    (unweightedNorm (Weighted.ball ρ) 1 f).toReal ^ 2 ≤
      stepConstant * (eLpNorm f 2 (vol (Weighted.ball ρ))).toReal *
        (unweightedNorm (Weighted.ball ρ) 2 f).toReal := by
  have hr : 0 < ρ := one_pos.trans_le h
  rw [ball_region] at hf ⊢
  have hu := cartesian hf
  obtain ⟨G,T,ho⟩ := hu.ordered
  have hu₁ : CartesianData (region 0 ρ) 1 2 f
      (fun α => Weighted.derivative (region 0 ρ) α f) := fun α ha =>
    hu α (Weighted.mem_indices.mpr ((Weighted.mem_indices.mp ha).trans (by norm_num)))
  have ho₁ : OrderedData (region 0 ρ) 1 2 f G T :=
    ⟨ho.value,ho.first,ho.second,fun _ => ho.gradient (by norm_num),fun h => absurd h (by norm_num)⟩
  have hq := Sobolev.Ball.Q_nonneg 2 (region 0 ρ) f G T
  have hs := Sobolev.Ball.size_nonneg (region 0 ρ) f
  have hA : Sobolev.Ball.A ρ ≤ Sobolev.Ball.A 1 :=
    mul_le_mul_of_nonneg_left (second_constant h) (Real.sqrt_nonneg _)
  have hM : 0 ≤ M₀ * Sobolev.Ball.A ρ :=
    mul_nonneg Sobolev.Ball.M₀_pos.le (Sobolev.Ball.A_pos hr).le
  have hi := pow_le_pow_left₀ (Sobolev.Ball.Q_nonneg 1 _ _ _ _) (Sobolev.Ball.interpolation hr ho) 2
  rw [first_quadratic hu₁ ho₁,mul_pow,mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hs,Real.sq_sqrt hq] at hi
  refine hi.trans ?_
  have hq' := Q_le hu ho
  have hA₁ : 0 ≤ M₀ * Sobolev.Ball.A 1 :=
    mul_nonneg Sobolev.Ball.M₀_pos.le (Sobolev.Ball.A_pos one_pos).le
  calc M₀ * Sobolev.Ball.A ρ * size (region 0 ρ) f * Q (region 0 ρ) 2 f G T
      ≤ M₀ * Sobolev.Ball.A 1 * size (region 0 ρ) f *
          (Real.sqrt 2 * (unweightedNorm (region 0 ρ) 2 f).toReal) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA Sobolev.Ball.M₀_pos.le) hs) hq' hq (mul_nonneg hA₁ hs)
    _ = _ := by
        rw [stepConstant,size]
        ring

end Curvature.Terminal.Interpolation
