import Curvature.Einstein.FixedCylinder.Value
import Curvature.Einstein.Calculus

/-!
# Cartesian supremum estimates on the fixed cylinder

For `st:a16-harmonic-overlap:model` take suprema in the extended
nonnegative reals. Ordered words representing the same multi-index
give the same derivative by smoothness. Repeating a value does not
change a supremum. The dependence on the higher data is recorded by
equality of costs for sequences agreeing through the indicated order.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (initialMetric initialVelocity)
open Iteration (Domain pathSize metricField timeJet Uniform)
open Reduction (State E)
open Filled.Ordered (Word array)
open Sobolev (axis directional)

variable {Λ a T B₂ R τ : ℝ} {D B A L : ℕ → ℝ} {h k : ConstraintFields.Field}
    {C : ℕ → ℕ → ℝ} {G : Iteration.Field E} {U : Iteration.Field State}

section Input
open scoped Matrix.Norms.Frobenius

def spatialNorm (m : ℕ) (f : ConstraintFields.Field) : ℝ≥0∞ :=
  ⨆ i : ℕ, ⨆ _ : i ≤ m, ⨆ w : Fin i → Fin 3, ⨆ x ∈ ball (0:Domain) 2,
    ENNReal.ofReal ‖iteratedFDeriv ℝ i f x (fun j => axis (w j))‖

structure Data (Λ a : ℝ) (A : ℕ → ℝ) (h k : ConstraintFields.Field) : Prop where
  patch : ConstraintFields.Patch (ball (0:Domain) 2) h k
  bounds : ∀ x ∈ ball (0:Domain) 2, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ
  vacuum : ConstraintFields.Vacuum (ball (0:Domain) 2) h k
  small : ∀ m, spatialNorm m (fun x => h x - 1) + spatialNorm m k ≤ ENNReal.ofReal (A m * a)

theorem spatial_le {f : ConstraintFields.Field} {m i : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hf : spatialNorm m f ≤ ENNReal.ofReal b)
    (hi : i ≤ m) (w : Fin i → Fin 3) {x : Domain} (hx : x ∈ ball (0:Domain) 2) :
    ‖iteratedFDeriv ℝ i f x (fun j => axis (w j))‖ ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  refine le_trans ?_ hf
  exact le_iSup₂_of_le i hi (le_iSup_of_le w (le_iSup₂_of_le x hx le_rfl))

theorem Data.control (d : Data Λ a A h k) (ha : 0 ≤ a) (hA : ∀ m, 0 ≤ A m)
    (m i : ℕ) (hi : i ≤ m) (w : Fin i → Fin 3) (x : Domain) (hx : x ∈ ball (0:Domain) 2) :
    ‖iteratedFDeriv ℝ i (fun y => h y - 1) x (fun j => axis (w j))‖ ≤ A m * a ∧
    ‖iteratedFDeriv ℝ i k x (fun j => axis (w j))‖ ≤ A m * a :=
  ⟨spatial_le (mul_nonneg (hA m) ha) (le_self_add.trans (d.small m)) hi w hx,
   spatial_le (mul_nonneg (hA m) ha) (le_add_self.trans (d.small m)) hi w hx⟩

theorem Data.base (d : Data Λ a A h k) (ha : 0 ≤ a) (hA : ∀ m, 0 ≤ A m)
    {x : Domain} (hx : x ∈ ball (0:Domain) 2) : ‖h x - 1‖ ≤ A 0 * a := by
  simpa only [iteratedFDeriv_zero_apply] using (d.control ha hA 0 0 le_rfl Fin.elim0 x hx).1

end Input

open scoped Matrix.Norms.L2Operator

def cylinderNorm (τ : ℝ) (m : ℕ) (g : X → Sym 4) : ℝ≥0∞ :=
  ⨆ i : ℕ, ⨆ _ : i ≤ m, ⨆ w : Word i, ⨆ t ∈ Icc (-τ) τ, ⨆ x ∈ ball (0:Domain) (5/4),
    ENNReal.ofReal ‖array i g t x w‖

private theorem directional_sub (v : X) (vs : List X) (g : X → Sym 4) :
    directional (v :: vs) (fun z => g z - eta) = directional (v :: vs) g := by
  induction vs generalizing v with
  | nil =>
    funext x
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := g) eta) v
  | cons w vs ih =>
    rw [directional, ih w]
    rfl

theorem array_sub {i : ℕ} (hi : 1 ≤ i) (w : Word i) (t : ℝ) (x : Domain) (g : X → Sym 4) :
    array i (fun z => g z - eta) t x w = array i g t x w := by
  cases i with
  | zero => omega
  | succ i =>
    change entryEquiv 4 (directional _ _ _) = entryEquiv 4 (directional _ _ _)
    rw [List.ofFn_succ,List.map_cons,directional_sub]

def inputCost (L A : ℕ → ℝ) (p : ℕ) := L p * A (p+1)

def orderCost (τ B₂ : ℝ) (D L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (i : ℕ) :=
  if i = 0 then A 0 + τ * Weighted.C₂.toReal * Filled.rates D C B₂ (inputCost L A) 0 2
  else mixedCost D C B₂ i (inputCost L A (i+1))

def cost (τ B₂ : ℝ) (D L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (m : ℕ) :=
  1 + ∑ i ∈ Finset.range (m+1), |orderCost τ B₂ D L C A i|

theorem cost_pos (τ B₂ : ℝ) (D L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (m : ℕ) :
    0 < cost τ B₂ D L C A m := by unfold cost; positivity

theorem cost_congr (τ B₂ : ℝ) (D L : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    {A A' : ℕ → ℝ} {m : ℕ} (he : ∀ n ≤ max 3 (m+2), A n = A' n) :
    cost τ B₂ D L C A m = cost τ B₂ D L C A' m := by
  unfold cost
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  unfold orderCost Filled.rates inputCost
  dsimp only
  rw [he 0 (by omega),he (max 2 (2+0)+1) (by omega),he (i+1+1) (by omega)]

theorem order_le (τ B₂ : ℝ) (D L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    {m i : ℕ} (hi : i ≤ m) :
    orderCost τ B₂ D L C A i ≤ cost τ B₂ D L C A m := by
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |orderCost τ B₂ D L C A j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_)
  exact le_add_of_nonneg_left zero_le_one

theorem closed_bound (hs : Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U)
    (ht : τ ∈ Ioo (0:ℝ) T) (ha : 0 ≤ a)
    (hb : ∀ j m : ℕ, pathSize (Icc (-τ) τ) m (timeJet τ j U) ≤
      Filled.rates D C B₂ (inputCost L A) j m * a)
    (hx : ∀ x ∈ ball (0:Domain) (5/4), ‖initialMetric h x - entryEquiv 4 eta‖ ≤ A 0 * a)
    (m : ℕ) :
    cylinderNorm τ m (fun z => metricField G z - eta) ≤
      ENNReal.ofReal (cost τ B₂ D L C A m * a) := by
  refine iSup_le fun i => iSup_le fun hi => iSup_le fun w => iSup_le fun t =>
    iSup_le fun h₁ => iSup_le fun x => iSup_le fun h₂ => ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (order_le τ B₂ D L C A hi) ha)
  by_cases hz : i = 0
  · subst i
    rw [orderCost,if_pos rfl]
    change ‖entryEquiv 4 (directional ((List.ofFn w).map axis) _ (point t x))‖ ≤ _
    rw [List.ofFn_zero,List.map_nil,directional,map_sub,Iteration.metricField_point]
    simpa only [Reduction.decode,ContinuousLinearEquiv.apply_symm_apply] using
      value hs ht hb x (hx x h₂) t (abs_le.mpr h₁)
  · have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hz
    rw [array_sub hi',orderCost,if_neg hz]
    exact mixed hs ht ha hb hi' w t h₁ x

end Curvature.Einstein.FixedCylinder
