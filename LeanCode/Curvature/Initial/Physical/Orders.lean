import Curvature.Initial.Annulus
import Curvature.Atoms.NormalizedWeights

/-!
# Comparing physical extension norms

In `st:fd059-1:physical` the supplied tame bound has the square
sum of all multi-index terms. The final estimate uses their sum,
with the same cardinality bound for both orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Physical

open Extension.Classical (X Sym eSym B Choices Setup sumNorm multiNorm Mem)
open Extension.Classical.Boundary (Fields)
open Weighted (JetIndex)
open Atoms.NormalizedWeights (scaleH scaleK)
open Annulus (Input Guarantees classicalSize)

theorem index_bound {s w : ℕ} (hs : s ≤ w) :
    Fintype.card (JetIndex s) ≤ (w+1)^3 := by
  let f : JetIndex s → Fin 3 → Fin (w+1) := fun α i =>
    ⟨α.val i,Nat.lt_succ_of_le ((Finset.single_le_sum (f := α.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ((Sobolev.mem_indices.mp α.property).trans hs))⟩
  have hf : Function.Injective f := fun α β h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hf

def count (w : ℕ) := ((w:ℝ)+1) ^ (3/2:ℝ)

theorem count_bound {s w : ℕ} (hs : s ≤ w) :
    Real.sqrt (Fintype.card (JetIndex s)) ≤ count w := by
  refine (Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr (index_bound hs))).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity),count]
  norm_num

def sum (w : ℕ) (g k : X → Sym) :=
  sumNorm ⊤ w (-1/2) (fun x => g x - eSym) + sumNorm ⊤ (w-1) (-3/2) k

theorem sum_compare (w : ℕ) (g k : X → Sym) :
    sum w g k ≤ ENNReal.ofReal (count w) *
      (multiNorm ⊤ w (-1/2) (fun x => g x - eSym) + multiNorm ⊤ (w-1) (-3/2) k) := by
  rw [sum,mul_add]
  exact add_le_add
    ((Extension.Classical.sum_comparison ..).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (count_bound (le_refl w))) _))
    ((Extension.Classical.sum_comparison ..).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (count_bound (Nat.sub_le w 1))) _))

theorem sum_eq {g k : X → Sym} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (w : ℕ) :
    sum w g k = Atoms.NormalizedWeights.size w eSym g k := by
  rw [sum,Atoms.NormalizedWeights.size,Atoms.weightedSum_eq (hg.sub contDiff_const),
    Atoms.weightedSum_eq hk]

theorem scale_smooth {g k : X → Sym} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (scaleH g) ∧ ContDiff ℝ ∞ (scaleK 1 k) := by
  have hl : ContDiff ℝ ∞ (fun x : X => (4:ℝ) • x) := contDiff_id.const_smul _
  exact ⟨hg.comp hl,(hk.comp hl).const_smul _⟩

theorem scale {g k : X → Sym} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    {w : ℕ} (hw : 1 ≤ w) :
    sum w (scaleH g) (scaleK 1 k) ≤ Atoms.NormalizedWeights.cost w * sum w g k := by
  obtain ⟨hh,hl⟩ := scale_smooth hg hk
  rw [sum_eq hh hl,sum_eq hg hk]
  exact Atoms.NormalizedWeights.compare eSym hg hk (abs_one) hw

def input (d : Input) (w : ℕ) :=
  classicalSize w (fun x => d.g x - eSym) + classicalSize (w-1) d.k

theorem input_eq (d : Input) {w : ℕ} (hw : 2 ≤ w) : input d w = d.data.D (w-2) := by
  change classicalSize w d.data.perturbation + classicalSize (w-1) d.data.k = _
  rw [Annulus.classicalSize_eq d.data.perturbation_smooth d.contains,
    Annulus.classicalSize_eq d.data.k_smooth d.contains,Extension.Classical.Data.D,
    Nat.sub_add_cancel hw,show w-2+1 = w-1 by omega]

theorem input_finite (d : Input) {w : ℕ} (hw : 2 ≤ w) : input d w < ⊤ :=
  (input_eq d hw).trans_lt (d.data.D_finite _)

def constant (T : ℕ → ℝ) (w : ℕ) :=
  (4:ℝ)^((w:ℝ)-3/2) * count w * T w

theorem constant_pos {T : ℕ → ℝ} {w : ℕ} (h : 0 < T w) : 0 < constant T w := by
  unfold constant count
  positivity

variable {c : Choices} {S : Setup c} {d : Input} {z : Fields c d.data S.s}
    {C : ℝ} {Cm T : ℕ → ℝ} (h : Guarantees S d z C Cm T)
include h

theorem low :
    sum 2 (scaleH z.g) (scaleK 1 z.k) ≤ 2 * ENNReal.ofReal C * d.η := by
  have he := scale h.smooth.1 h.smooth.2 (by decide : 1 ≤ 2)
  rw [Atoms.NormalizedWeights.cost_two] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_right h.low _)

theorem tame {w : ℕ} (hw : 2 ≤ w) :
    sum w (scaleH z.g) (scaleK 1 z.k) ≤ ENNReal.ofReal (constant T w) * input d w := by
  refine (scale h.smooth.1 h.smooth.2 (show 1 ≤ w by omega)).trans
    ((mul_le_mul_right ((sum_compare w z.g z.k).trans (mul_le_mul_right (h.tame w hw) _)) _).trans_eq ?_)
  rw [input_eq d hw,constant,ENNReal.ofReal_mul (by unfold count; positivity),
    ENNReal.ofReal_mul (by positivity),Atoms.NormalizedWeights.cost,mul_assoc,mul_assoc]

end Curvature.Initial.Physical
