import Curvature.Registration.Prefix.Induction.Step
import Curvature.Registration.Prefix.Induction.Unscale
import Curvature.Registration.Prefix.Jets
import Curvature.Registration.Prefix.Initial.Product

/-!
# Physical and reference factors on a single prefix

The sums in a family are on the same closed comparison regions at
every order. The physical quantities use the given normal labels at
the original times, including the two ends of the interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo)
open Extension.Classical (Choices Setup)

universe u v w z a b k
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ Tlow : ℝ} {m j : ℕ}
    {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    {P : Parameters V A B} {hK : 0 ≤ K} {hv : 0 < v₀}
    {X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m}
    {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι)

def prior (X : PhysicalPrefix K v₀ Tlow η (P.r hK hv) m) (q : ℕ) (s : Stage) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ q → ∀ t : X.W.J, X.h p t ≤ s.C * X.Q p

def familySize (j : ℕ) := ellTwo fun i => (Z.family.I i).totalY j

def windowLength := V.F.ℓ (X.intervalWindow l t hlt).d

theorem familySize_zero : familySize Z 0 = 0 := by
  simp [familySize,Family.Base.totalY,ellTwo,
    ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2⁻¹ by positivity)]

theorem short_length {τ : ℝ} (hτ : τ ∈ Ioc 0 P.τg)
    (ht : t.val - l.val ≤ P.c₁ * P.r hK hv * τ) :
    windowLength (P := P) (hK := hK) (hv := hv) (X := X) (hlt := hlt) ≤ τ := by
  rw [windowLength,X.intervalWindow_length]
  exact (P.subwindow hK hv ⟨sub_pos.mpr hlt,ht⟩ hτ).2

def budgetFactor (F : FamilyConstants) (b : ℕ → ℝ) (j : ℕ) :=
  F.C' * ∑ p ∈ Finset.range (j+1), b p

theorem budget_bound (i : ι) {p : ℕ} (hp : p ≤ j) :
    (Z.family.I i).budget p ≤ ENNReal.ofReal (budgetFactor V.F B.b j) *
      (X.hₑ p t + ENNReal.ofReal η) := by
  let I := Z.family.I i
  have hc : V.F.C' * B.b p ≤ budgetFactor V.F B.b j :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := B.b)
      (fun q _ => zero_le_one.trans (B.one_b q)) (Finset.mem_range.mpr (by omega)))
      (zero_le_one.trans V.F.C'_ge)
  have he : I.H p ≤ X.hₑ p t := I.H_le_size p |>.trans_eq (X.jetSize l t hlt p t)
  have hu := ENNReal.ofReal_le_ofReal (I.Dq_bound B p)
  rw [I.ofReal_Dq B,ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans V.F.C'_ge)
    (zero_le_one.trans (B.one_b p))),ENNReal.ofReal_add ENNReal.toReal_nonneg P.size.1.le,
    ENNReal.ofReal_toReal (I.H_finite p).ne] at hu
  exact hu.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (add_le_add he le_rfl))

theorem budget_lower (i : ι) (s : Stage) (h : prior (P := P) X (j-1) s)
    {p : ℕ} (hp : 1 ≤ p) (hj : p < j) (hm : j ≤ m) :
    (Z.family.I i).budget p ≤ ENNReal.ofReal (budgetFactor V.F B.b j) * ENNReal.ofReal s.C *
      (X.Qₑ p + 1) := by
  have hu := ENNReal.ofReal_le_ofReal (h p hp (by omega) t)
  rw [X.ofReal_h (by omega : p ≤ m),ENNReal.ofReal_mul (zero_le_one.trans s.one_le),
    X.ofReal_Q (by omega : p ≤ m)] at hu
  refine (budget_bound Z i hj.le).trans ?_
  rw [mul_assoc, mul_add (ENNReal.ofReal s.C),mul_one]
  exact mul_le_mul_right (add_le_add hu (ENNReal.ofReal_le_ofReal (A.size.2.trans s.one_le))) _

theorem product (X : PhysicalPrefix K v₀ Tlow η (P.r hK hv) m) (hj : 1 ≤ j) (hm : j ≤ m)
    (d e : ℕ) (hde : d+e ≤ j) :
    X.Qₑ d * X.Qₑ e ≤ ENNReal.ofReal (PhysicalPrefix.productFactor j) * X.Qₑ (d+e) := by
  have hk := zero_le_one.trans (PhysicalPrefix.productFactor_ge j)
  have hn := X.initial_product hj hm hde
  have h₀ : X.Q 0 ≤ 1 := X.Q_zero.trans X.size.2
  have he := ENNReal.ofReal_le_ofReal (hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hk h₀) (X.Q_nonneg _)))
  rw [ENNReal.ofReal_mul (X.Q_nonneg _),ENNReal.ofReal_mul hk,
    X.ofReal_Q (by omega : d ≤ m),X.ofReal_Q (by omega : e ≤ m),
    X.ofReal_Q (by omega : d+e ≤ m)] at he
  exact he

end Curvature.Registration.Prefix.Induction
