import Curvature.Initial.ForcedStrip.Second.Closure

/-!
# Second angular bounds for the strip phase

Theorem 49.27 (`st:initial-angular:second-theorem`).
The chosen pair depends only on the leaf constant. Its first-order
inputs come from the already selected first pair. The last estimate
includes the ordinary half-order trace on the closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (stripSup timeSup leafH)
open Low (vectorSize)
open SecondNormal (error)

namespace Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000

def constant (CL : ℝ) :=
  let b := SecondNormal.constant CL
  let a := c CL
  let t := 2 * factor a
  t + 2*b + b*(t+1) + 2*a

def Output (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (ε C₂ : ℝ) :=
  total F w g d ≤ ENNReal.ofReal C₂ * ENNReal.ofReal ε ∧
  stripSup F w (vectorSize g (F.Z w g d)) ≤ ENNReal.ofReal C₂ ∧
  error F w g d + F.tensorNorm g w 2 (F.T₂ w g d) +
    timeSup (fun s => leafH F w s (1/2) (F.secondLapse w g d)) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal ε

theorem constant_pos (CL : ℝ) : 0 < constant CL := by
  have hb := zero_lt_one.trans_le (SecondNormal.constant_one CL)
  have hc := zero_lt_one.trans_le (c_one CL)
  have hf := factor_pos CL
  unfold constant
  dsimp only
  positivity

theorem constant_eq (CL : ℝ) :
    let b := ENNReal.ofReal (SecondNormal.constant CL)
    let a := ENNReal.ofReal (c CL)
    let t := 2 * ENNReal.ofReal (factor (c CL))
    ENNReal.ofReal (constant CL) = t + 2*b + b*(t+1) + 2*a := by
  have hb := zero_lt_one.trans_le (SecondNormal.constant_one CL)
  have hc := zero_lt_one.trans_le (c_one CL)
  have hf := factor_pos CL
  simp (disch := positivity) only [constant,ENNReal.ofReal_add,ENNReal.ofReal_mul,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one]

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ threshold CL) (d : Direction w)

local notation "R" => total F w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₂ w g d
local notation "Y" => F.Z₂ w g d
local notation "δ" => ENNReal.ofReal ε
local notation "a" => ENNReal.ofReal (c CL)
local notation "b" => ENNReal.ofReal (SecondNormal.constant CL)
local notation "t" => (2 * ENNReal.ofReal (factor (c CL)))

include H hε

theorem half_trace :
    timeSup (fun s => leafH F w s (1/2) (F.secondLapse w g d)) ≤ 2 * a * δ := by
  refine (SecondLapse.trace_bound H (first hε) (size H hε d)).trans
    ((lapse_factor H d).trans ((mul_le_mul_right (total_bound H hε d) _).trans_eq ?_))
  ring

theorem estimate : Output F g w d ε (constant CL) := by
  obtain ⟨hz,ht,_⟩ := SecondNormal.estimate H (first hε) d
  have hs := small H hε d
  have hy : Y ≤ R := le_add_self
  have hu : 1+Y ≤ 2 := (add_le_add le_rfl hy).trans (total_bound H hε d)
  have hr : R ≤ t * δ := le_self_add.trans hs
  have hn : stripSup F w (vectorSize g Z) ≤ 2 * b :=
    le_self_add.trans (hz.trans ((mul_le_mul_right hu b).trans_eq (mul_comm ..)))
  have ht' : F.tensorNorm g w 2 T ≤ b * (t+1) * δ := by
    rw [mul_assoc,add_mul,one_mul]
    exact ht.trans (mul_le_mul_right (add_le_add (hy.trans hr) le_rfl) _)
  have he : error F w g d ≤ t * δ := le_add_self.trans hs
  rw [Output,constant_eq]
  refine ⟨hr.trans (mul_le_mul_left (le_self_add.trans (le_self_add.trans le_self_add)) _),
    hn.trans (le_add_self.trans (le_self_add.trans le_self_add)),?_⟩
  rw [add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (he.trans le_self_add) ht') (half_trace H hε d)

end Second

theorem second_angular (CL : ℝ) (hc : 1 ≤ CL) :
    ∃ ε₃ ∈ Ioc (0:ℝ) (min (First.threshold CL) (min (4*CL)⁻¹ (8*CL^2)⁻¹)),
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {τ : Types} {ε : ℝ} {g k : Field} {F : Phase},
        Datum τ CL ε g k F → ε ≤ ε₃ → ∀ {w : Sphere} (d : Direction w),
          Second.Output F g w d ε C₂ := by
  refine ⟨Second.threshold CL,Second.threshold_mem hc,Second.constant CL,
    Second.constant_pos CL,?_⟩
  intro τ ε g k F H hε w d
  exact Second.estimate H hε d

end Curvature.Initial.ForcedStrip
