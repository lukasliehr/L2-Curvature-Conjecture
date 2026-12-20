import Curvature.Extension.Radial.RightInverse.Solution
import Curvature.Weighted.Products.Basic

/-!
# Exact source and target norms

For `sc:ce-radial:momentum-right-inverse`, the source Hilbert norm is
exactly the weighted L² norm of the pair. The desired sum of all target
partial norms is equivalent to the correction Hilbert norm. We record
the uniform estimates in that sum norm for all translation derivatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial
open Weighted Classical
open scoped RightInverse

variable {f : X → SourceValue}

def SourceMem (f : X → SourceValue) := MemLp (fun x => p x • f x) 2 volume

theorem SourceMem.fst (h : SourceMem f) : MemLp (fun x => p x • (f x).fst) 2 volume :=
  MemLp.continuousLinearMap_comp h (WithLp.fstL 2 ℝ ℝ X)

theorem SourceMem.snd (h : SourceMem f) : MemLp (fun x => p x • (f x).snd) 2 volume :=
  MemLp.continuousLinearMap_comp h (WithLp.sndL 2 ℝ ℝ X)

def SourceMem.toY (h : SourceMem f) : Y :=
  WithLp.toLp 2 (source (f := fun x => (f x).fst) h.fst, source (f := fun x => (f x).snd) h.snd)

theorem SourceMem.represents (h : SourceMem f) : RepresentsY h.toY f :=
  ⟨source_repr h.fst, source_repr h.snd⟩

theorem SourceMem.norm (h : SourceMem f) :
    ENNReal.ofReal ‖h.toY‖ = eLpNorm (fun x => p x • f x) 2 volume := by
  let g := fun x => p x • f x
  have he : ENNReal.ofReal ‖h.toY‖ ^ 2 = eLpNorm g 2 volume ^ 2 := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _), pair_sq]
    have h₁ : ENNReal.ofReal ‖h.toY.fst‖ = eLpNorm (fun x => (g x).fst) 2 volume :=
      source_norm h.fst
    have h₂ : ENNReal.ofReal ‖h.toY.snd‖ = eLpNorm (fun x => (g x).snd) 2 volume :=
      source_norm h.snd
    have hs {E : Type} [NormedAddCommGroup E] (u : X → E) :
        eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 :=
      by simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := volume) (p := 2) two_ne_zero
    rw [h₁, h₂, hs, hs, hs]
    have hm : AEMeasurable (fun x => ‖(g x).fst‖ₑ ^ 2) volume := h.fst.1.enorm.pow_const _
    rw [← lintegral_add_left' hm]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact le_antisymm (le_of_sq_eNorm he.le) (le_of_sq_eNorm he.ge)

theorem SourceMem.exterior (h : SourceMem f) (hf : Outside f) : ExteriorSource h.toY := by
  constructor
  · filter_upwards [ae_restrict_of_ae h.represents.1, hf] with x hx hx'
    rw [hx, hx']
    rfl
  · filter_upwards [ae_restrict_of_ae h.represents.2, hf] with x hx hx'
    rw [hx, hx']
    rfl

/-- Literal sum of the two left-hand sides of the weighted convolution estimate. -/
def targetSize (z : Correction) :=
  sumNorm ⊤ 2 (-1/2) z.val.fst.repr + sumNorm ⊤ 1 (-3/2) z.val.snd.repr

def slotCost (n : ℕ) := Real.sqrt (Fintype.card (JetIndex n))

def targetCost := slotCost 2 + slotCost 1

theorem targetCost_nonneg : 0 ≤ targetCost := by unfold targetCost slotCost; positivity

theorem slot_bound {s : ℕ} {ν : ℝ} (u : Ordered Sym s ν) :
    sumNorm ⊤ s ν u.repr ≤ ENNReal.ofReal (slotCost s) * ENNReal.ofReal ‖u‖ := by
  erw [Ordered.norm_eq u]
  exact (sum_comparison _ _ _ _).2.trans (mul_le_mul_right (ordered_comparison _ _ _ _).1 _)

theorem targetSize_bound (z : Correction) :
    targetSize z ≤ ENNReal.ofReal targetCost * ENNReal.ofReal ‖z‖ := by
  have hf : ‖z.val.fst‖ ≤ ‖z‖ := WithLp.norm_fst_le _ z.val
  have hg : ‖z.val.snd‖ ≤ ‖z‖ := WithLp.norm_snd_le _ z.val
  rw [targetCost, slotCost, slotCost, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), add_mul]
  exact add_le_add
    ((slot_bound z.val.fst).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hf) _))
    ((slot_bound z.val.snd).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hg) _))

theorem targetSize_finite (z : Correction) : targetSize z < ⊤ :=
  (targetSize_bound z).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem Q_derivative_norm (χ : Transition) :
    ∃ B : ℕ → ℝ, ∀ n : ℕ, 0 ≤ B n ∧ ∀ (h : X) (v : Fin n → X) (u : Y),
      targetSize (iteratedFDeriv ℝ n (Q χ) h v u) ≤
        ENNReal.ofReal (B n * (∏ i, ‖v i‖)) * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C, hC⟩ := Q_uniform χ
  refine ⟨fun n => targetCost * C n, fun n =>
    ⟨mul_nonneg targetCost_nonneg (hC n).1.le, fun h v u => ?_⟩⟩
  have hc := (hC n).1
  refine (targetSize_bound _).trans ((mul_le_mul_right
    (ENNReal.ofReal_le_ofReal ((hC n).2 h v u)) _).trans_eq ?_)
  rw [mul_assoc targetCost, ENNReal.ofReal_mul targetCost_nonneg, mul_assoc (ENNReal.ofReal targetCost),
    ENNReal.ofReal_mul (show 0 ≤ C n * ∏ i, ‖v i‖ by positivity)]

theorem Q_norm (χ : Transition) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : X) (u : Y),
      targetSize (Q χ h u) ≤ ENNReal.ofReal B * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C, hC⟩ := Q_bounded χ
  let A := max 1 (C 0)
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hc := targetCost_nonneg
  refine ⟨1 + targetCost * A, by positivity, fun h u => ?_⟩
  have hb : ‖Q χ h‖ ≤ A := by
    have hh := hC 0 h (mem_univ _)
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh.trans (le_max_right _ _)
  have hu := ((Q χ h).le_opNorm u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
  refine (targetSize_bound _).trans ((mul_le_mul_right (ENNReal.ofReal_le_ofReal hu) _).trans ?_)
  rw [ENNReal.ofReal_mul ha.le, ← mul_assoc, ← ENNReal.ofReal_mul hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _

end Curvature.Extension.Radial
