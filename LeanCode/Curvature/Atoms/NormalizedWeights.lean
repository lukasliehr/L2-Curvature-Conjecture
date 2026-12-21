import Curvature.Atoms.NormalizedWeights.Term
import Curvature.Atoms.NormalizedWeights.Gradient

/-!
# Weighted norms under the factor-four normalization

Lemma 36.24 (`st:fd039-1:normalized-weights`). The reference array
is arbitrary and constant, in particular it may be the Cartesian
identity tensor. Either sign is permitted in the second form.
All the sums are extended norms with their finiteness proved below.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Atoms.NormalizedWeights

open Weighted (X MemWeighted)
open Sobolev (classicalGradient)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def scaleH (h : X → E) (x : X) := h ((4:ℝ) • x)

def scaleK (σ : ℝ) (k : X → F) (x : X) := (4*σ) • k ((4:ℝ) • x)

def size (w : ℕ) (e : E) (h : X → E) (k : X → F) :=
  weightedSum w (-1/2) (fun x => h x - e) + weightedSum (w-1) (-3/2) k

variable {h : X → E} {k : X → F} {σ : ℝ}

theorem scaleK_eq (σ : ℝ) (k : X → F) :
    scaleK σ k = fun x => σ • (4:ℝ) • k ((4:ℝ) • x) := by
  funext x
  rw [scaleK,mul_comm,smul_smul]

set_option maxHeartbeats 550000 in
theorem compare (e : E) (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hs : |σ| = 1) {w : ℕ} (hw : 1 ≤ w) :
    size w e (scaleH h) (scaleK σ k) ≤ cost w * size w e h k := by
  have hb := second (w-1) hs hk
  rw [Nat.sub_add_cancel hw,← scaleK_eq] at hb
  rw [size,size,mul_add]
  have hm := metric hw (hh.sub (contDiff_const (c := e)))
  exact add_le_add hm hb

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem normalized_weights (e : E) (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hs : |σ| = 1) (hm : ∀ j, MemWeighted ⊤ j (-1/2) (fun x => h x - e))
    (hl : ∀ j, MemWeighted ⊤ j (-3/2) k) :
    (∀ j, MemWeighted ⊤ j (-1/2) (fun x => scaleH h x - e) ∧
      MemWeighted ⊤ j (-3/2) (scaleK σ k)) ∧
    (∀ w, size w e h k < ⊤ ∧ size w e (scaleH h) (scaleK σ k) < ⊤) ∧
    size 2 e (scaleH h) (scaleK σ k) ≤ 2 * size 2 e h k ∧
    (∀ w, 2 ≤ w → size w e (scaleH h) (scaleK σ k) ≤
      ENNReal.ofReal ((4:ℝ)^((w:ℝ)-3/2)) * size w e h k) ∧
    eLpNorm (classicalGradient (scaleH h)) 2 volume =
      ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * eLpNorm (classicalGradient h) 2 volume ∧
    eLpNorm (classicalGradient h) 2 volume ≤ size 2 e h k ∧
    eLpNorm (classicalGradient (scaleH h)) 2 volume ≤
      ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * size 2 e h k ∧
    eLpNorm (classicalGradient (scaleH h)) 2 volume < ⊤ := by
  have hc : ContDiff ℝ ∞ (fun x => scaleH h x - e) :=
    (hh.comp (f := fun x : X => (4:ℝ) • x) (by fun_prop)).sub contDiff_const
  have hd : ContDiff ℝ ∞ (scaleK σ k) :=
    (hk.comp (f := fun x : X => (4:ℝ) • x) (by fun_prop)).const_smul _
  have hf (w) : size w e h k < ⊤ := ENNReal.add_lt_top.mpr
    ⟨(weightedSum_class (hh.sub (contDiff_const (c := e))) EventuallyEq.rfl _ _).mpr (hm w),
      (weightedSum_class hk EventuallyEq.rfl _ _).mpr (hl (w-1))⟩
  have hn (j : ℕ) : MemWeighted ⊤ j (-1/2) (fun x => scaleH h x - e) ∧
      MemWeighted ⊤ j (-3/2) (scaleK σ k) := by
    have H := (compare e hh hk hs (Nat.succ_pos j)).trans_lt
      (ENNReal.mul_lt_top (cost_finite _) (hf (j+1)))
    obtain ⟨H₁,H₂⟩ := ENNReal.add_lt_top.mp H
    exact ⟨((weightedSum_class hc EventuallyEq.rfl _ _).mp H₁).of_le (Nat.le_succ j),
      (weightedSum_class hd EventuallyEq.rfl _ _).mp H₂⟩
  have h₂ := compare e hh hk hs (by decide : 1 ≤ 2)
  rw [cost_two] at h₂
  have hg : eLpNorm (classicalGradient h) 2 volume ≤ size 2 e h k :=
    (gradient_bound hh e).trans le_self_add
  have hg' : eLpNorm (classicalGradient (scaleH h)) 2 volume ≤
      ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * size 2 e h k := by
    unfold scaleH
    rw [gradient_scale]
    exact mul_le_mul_right hg _
  exact ⟨hn,fun w => ⟨hf w,ENNReal.add_lt_top.mpr
    ⟨(weightedSum_class hc EventuallyEq.rfl _ _).mpr (hn w).1,
      (weightedSum_class hd EventuallyEq.rfl _ _).mpr (hn (w-1)).2⟩⟩,
    h₂,fun _ hw => compare e hh hk hs (le_trans (by decide : 1 ≤ 2) hw),
    gradient_scale h,hg,hg',hg'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf _))⟩

end Curvature.Atoms.NormalizedWeights
