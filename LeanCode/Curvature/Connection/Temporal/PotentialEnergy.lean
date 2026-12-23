import Curvature.Connection.Temporal.LeafEquation
import Curvature.Elliptic.ReferenceChart.Interpolation

/-!
# The two energy estimates for one entry of the curl potential

For `st:fd038-2:potential-array`. The equation of an entry and its time derivative are tested with
the entry and with its time derivative. Hölder's inequality with the exponents `(3,6,2)` and
`(2,3,6/5)` bounds both sources by the sizes of the connection on the leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.LeafEquation

open Harmonic (X)
open Sobolev (classicalGradient S₃ S₃_pos)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

theorem exponents : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ ∧ (2:ℝ≥0∞)⁻¹ + 3⁻¹ = (6/5)⁻¹ ∧
    (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
  refine ⟨?_,?_,?_⟩ <;>
  · rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num

theorem scalar_product {p₁ p₂ p : ℝ≥0∞} (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) {a b : X → ℝ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume) :
    eLpNorm (fun x => a x * b x) p volume ≤ eLpNorm a p₁ volume * eLpNorm b p₂ volume :=
  holder_bound (B := fun a b : ℝ => a * b) h (fun a b => (norm_mul a b).le) ha hb

/-- The third norm is bounded by the second and the sixth norm. -/
theorem third_norm {E : Type*} [NormedAddCommGroup E] {f : X → E} (h₂ : MemLp f 2 volume)
    (h₆ : MemLp f 6 volume) :
    eLpNorm f 3 volume ≤ eLpNorm f 2 volume + eLpNorm f 6 volume := by
  obtain ⟨h,hb⟩ := Elliptic.ReferenceChart.interpolate (s := 3) ⟨by norm_num,by norm_num⟩ h₂ h₆
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp] at hb
  rw [← ENNReal.ofReal_toReal h.2.ne,← ENNReal.ofReal_toReal h₂.2.ne,
    ← ENNReal.ofReal_toReal h₆.2.ne,← ENNReal.ofReal_add ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (hb.trans (max_le_add_of_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg))

/-- The numbers bounding the connection on one leaf. -/
structure LeafSizes (a a₀ τ : X → ℝ) (k : ℝ≥0∞) : Prop where
  space : AEStronglyMeasurable a volume
  time : AEStronglyMeasurable a₀ volume
  rate : AEStronglyMeasurable τ volume
  two : eLpNorm a 2 volume ≤ k
  three : eLpNorm a 3 volume ≤ k
  six : eLpNorm a 6 volume ≤ k
  temporal : eLpNorm a₀ 6 volume ≤ k
  derivative : eLpNorm τ 2 volume ≤ k

variable {ℓ L c : ℝ} {k : ℝ≥0∞} {Q : X → Mat₃} {a a₀ τ : X → ℝ}

/-- The equation tested with the entry itself. -/
theorem first_energy (hℓ : 0 < ℓ) (hQ : Continuous Q)
    (hl : ∀ x (v : X), ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (Q x) v,v⟫)
    (hL : ∀ x, ‖euclideanOperator (Q x)‖ ≤ L) (hk : k ≠ ⊤) (hS : LeafSizes a a₀ τ k)
    {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (u₆ : MemLp u 6 volume)
    (u₂ : MemLp (classicalGradient u) 2 volume) {F : X → X} {f : X → ℝ}
    (mF : AEStronglyMeasurable F volume) (mf : AEStronglyMeasurable f volume)
    (bF : ∀ x, ‖F x‖ ≤ c * ‖a x‖) (bf : ∀ x, ‖f x‖ ≤ c * ‖a x * a x‖)
    (hw : ∀ v : X → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪euclideanOperator (Q x) (classicalGradient u x) + F x,classicalGradient v x⟫ =
        ∫ x, f x * v x) :
    ENNReal.ofReal ℓ * eLpNorm (classicalGradient u) 2 volume ≤
        ENNReal.ofReal c * (k + ENNReal.ofReal S₃ * k ^ 2) ∧
      eLpNorm u 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (classicalGradient u) 2 volume := by
  have h₁ : eLpNorm F 2 volume ≤ ENNReal.ofReal c * k :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall bF) 2).trans (mul_le_mul_right hS.two _)
  have h₂ : eLpNorm f (6/5) volume ≤ ENNReal.ofReal c * k ^ 2 := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall bf) _).trans (mul_le_mul_right ?_ _)
    rw [sq]
    exact (scalar_product exponents.2.1 hS.space hS.space).trans (mul_le_mul' hS.two hS.three)
  have hc : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨h₃,h₄⟩ := energy_bound hℓ hQ hl hL hu u₆ u₂
    ⟨mF,h₁.trans_lt (ENNReal.mul_lt_top hc.lt_top hk.lt_top)⟩
    ⟨mf,h₂.trans_lt (ENNReal.mul_lt_top hc.lt_top (ENNReal.pow_lt_top hk.lt_top))⟩ hw
  refine ⟨h₃.trans ((add_le_add h₁ (mul_le_mul_right h₂ _)).trans_eq ?_),h₄⟩
  ring

/-- The differentiated equation tested with the time derivative of the entry. -/
theorem second_energy (hℓ : 0 < ℓ) (hQ : Continuous Q)
    (hl : ∀ x (v : X), ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (Q x) v,v⟫)
    (hL : ∀ x, ‖euclideanOperator (Q x)‖ ≤ L) (hk : k ≠ ⊤) (hS : LeafSizes a a₀ τ k)
    {w : X → ℝ} (hw' : ContDiff ℝ ∞ w) (w₆ : MemLp w 6 volume)
    (w₂ : MemLp (classicalGradient w) 2 volume) {d : X → ℝ}
    (md : AEStronglyMeasurable d volume) (d₆ : eLpNorm d 6 volume ≤ 2 * k)
    {F : X → X} {f : X → ℝ} (mF : AEStronglyMeasurable F volume)
    (mf : AEStronglyMeasurable f volume)
    (bF : ∀ x, ‖F x‖ ≤ c * ‖a x * d x + τ x + a x * a x + a x * a₀ x‖)
    (bf : ∀ x, ‖f x‖ ≤ c * ‖τ x * a x‖)
    (hw : ∀ v : X → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪euclideanOperator (Q x) (classicalGradient w x) + F x,classicalGradient v x⟫ =
        ∫ x, f x * v x) :
    ENNReal.ofReal ℓ * eLpNorm (classicalGradient w) 2 volume ≤
        ENNReal.ofReal c * (k + 4 * k ^ 2 + ENNReal.ofReal S₃ * k ^ 2) ∧
      eLpNorm w 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (classicalGradient w) 2 volume := by
  have p₁ : eLpNorm (fun x => a x * d x) 2 volume ≤ 2 * k ^ 2 :=
    (scalar_product exponents.1 hS.space md).trans ((mul_le_mul' hS.three d₆).trans_eq (by ring))
  have p₂ : eLpNorm (fun x => a x * a x) 2 volume ≤ k ^ 2 :=
    (scalar_product exponents.1 hS.space hS.space).trans
      ((mul_le_mul' hS.three hS.six).trans_eq (sq k).symm)
  have p₃ : eLpNorm (fun x => a x * a₀ x) 2 volume ≤ k ^ 2 :=
    (scalar_product exponents.1 hS.space hS.time).trans
      ((mul_le_mul' hS.three hS.temporal).trans_eq (sq k).symm)
  have m₁ := hS.space.mul md
  have m₂ := hS.space.mul hS.space
  have m₃ := hS.space.mul hS.time
  have h₁ : eLpNorm F 2 volume ≤ ENNReal.ofReal c * (k + 4 * k ^ 2) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall bF) 2).trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_add_le ((m₁.add hS.rate).add m₂) m₃ one_le_two).trans ?_
    refine (add_le_add_left ((eLpNorm_add_le (m₁.add hS.rate) m₂ one_le_two).trans
      (add_le_add_left (eLpNorm_add_le m₁ hS.rate one_le_two) _)) _).trans ?_
    exact (add_le_add (add_le_add (add_le_add p₁ hS.derivative) p₂) p₃).trans_eq (by ring)
  have h₂ : eLpNorm f (6/5) volume ≤ ENNReal.ofReal c * k ^ 2 := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall bf) _).trans (mul_le_mul_right ?_ _)
    rw [sq]
    exact (scalar_product exponents.2.1 hS.rate hS.space).trans
      (mul_le_mul' hS.derivative hS.three)
  have hc : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hk₂ : k ^ 2 < ⊤ := ENNReal.pow_lt_top hk.lt_top
  obtain ⟨h₃,h₄⟩ := energy_bound hℓ hQ hl hL hw' w₆ w₂
    ⟨mF,h₁.trans_lt (ENNReal.mul_lt_top hc.lt_top (ENNReal.add_lt_top.mpr
      ⟨hk.lt_top,ENNReal.mul_lt_top (by simp) hk₂⟩))⟩
    ⟨mf,h₂.trans_lt (ENNReal.mul_lt_top hc.lt_top hk₂)⟩ hw
  refine ⟨h₃.trans ((add_le_add h₁ (mul_le_mul_right h₂ _)).trans_eq ?_),h₄⟩
  ring

/-- A smooth multiple `w = n f` of an energy function by a factor in `[0,1]` with gradient in `L³`
is an energy function. -/
theorem multiple_energy {n f w : X → ℝ} (hn : ContDiff ℝ ∞ n) (h₀ : ∀ x, 0 ≤ n x)
    (h₁ : ∀ x, n x ≤ 1) (hf : ContDiff ℝ ∞ f) (he : ∀ x, w x = n x * f x)
    (n₃ : eLpNorm (classicalGradient n) 3 volume ≠ ⊤) (f₆ : MemLp f 6 volume)
    (f₂ : MemLp (classicalGradient f) 2 volume) :
    MemLp w 6 volume ∧ MemLp (classicalGradient w) 2 volume := by
  obtain rfl : w = fun x => n x * f x := funext he
  have hw : ContDiff ℝ ∞ fun x => n x * f x := hn.mul hf
  have hcn : Continuous (classicalGradient n) :=
    Sobolev.classicalGradient_continuous (hn.of_le (by simp))
  refine ⟨f₆.of_le hw.continuous.aestronglyMeasurable (.of_forall fun x => ?_),?_⟩
  · rw [norm_mul,Real.norm_of_nonneg (h₀ x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁ x)
  have hg (x : X) : classicalGradient (fun x => n x * f x) x =
      n x • classicalGradient f x + f x • classicalGradient n x := by
    ext j
    change fderiv ℝ (fun x => n x * f x) x (Sobolev.axis j) =
      n x * fderiv ℝ f x (Sobolev.axis j) + f x * fderiv ℝ n x (Sobolev.axis j)
    rw [fderiv_fun_mul (hn.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    rfl
  have mg : AEStronglyMeasurable (fun x => ‖f x‖ * ‖classicalGradient n x‖) volume :=
    (hf.continuous.norm.mul hcn.norm).aestronglyMeasurable
  have hp : MemLp (fun x => ‖f x‖ * ‖classicalGradient n x‖) 2 volume := by
    refine ⟨mg,(scalar_product exponents.2.2 hf.continuous.norm.aestronglyMeasurable
      hcn.norm.aestronglyMeasurable).trans_lt ?_⟩
    rw [eLpNorm_norm,eLpNorm_norm]
    exact ENNReal.mul_lt_top f₆.2 n₃.lt_top
  refine (f₂.norm.add hp).of_le (Sobolev.classicalGradient_continuous
    (hw.of_le (by simp))).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [hg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (h₀ x)]
  exact (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (h₁ x)) _).trans
    (le_abs_self _)

end Curvature.Connection.Temporal.LeafEquation
