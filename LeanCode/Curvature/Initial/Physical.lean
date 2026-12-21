import Curvature.Initial.Physical.Orders
import Curvature.Initial.Dilation

/-!
# The normalized physical extension and its tame estimate

Lemma `st:fd059-1:physical`. All fields are the normalized
representatives selected by the given annulus witness. The same
witness supplies both the low constant and all higher-order constants.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Physical

open Extension.Classical (X Sym eSym Choices Setup Elliptic matrixField metricTrace
  scalarCurvature normKsq)
open Extension.Classical.Boundary (Fields)
open Extension.Radial (partial₁)
open Atoms.NormalizedWeights (scaleH scaleK)
open Annulus (Input Guarantees Witness selected)

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def Constraints (g k : X → Sym) : Prop :=
  ∀ x : X, metricTrace (matrixField g) (matrixField k) x = 0 ∧
    Extension.Classical.divergence partial₁ (matrixField g) (matrixField k) x = 0 ∧
    Extension.Classical.scalarCurvature partial₁ (matrixField g) x = normKsq (matrixField g) (matrixField k) x

theorem second_eq (k : X → Sym) :
    matrixField (scaleK 1 k) = Dilation.second 4 (matrixField k) := by
  unfold matrixField scaleK
  rw [mul_one]
  rfl

theorem pullback (g k : X → Sym) :
    ((4:ℝ)^2)⁻¹ • Dilation.pullback 4 (matrixField g) = matrixField (scaleH g) ∧
    (4:ℝ)⁻¹ • Dilation.pullback 4 (matrixField k) = matrixField (scaleK 1 k) := by
  rw [second_eq]
  exact Dilation.normalized _ _ (by norm_num : (0:ℝ) < 4)

theorem constraints {g k : X → Sym} (he : Constraints g k) :
    Constraints (scaleH g) (scaleK 1 k) := by
  intro x
  have hc := he ((4:ℝ) • x)
  rw [second_eq]
  change metricTrace (Dilation.metric 4 (matrixField g)) _ _ = _ ∧
    Extension.Classical.divergence partial₁ (Dilation.metric 4 (matrixField g)) _ _ = _ ∧
    Extension.Classical.scalarCurvature partial₁ (Dilation.metric 4 (matrixField g)) _ =
      normKsq (Dilation.metric 4 (matrixField g)) _ _
  rw [Dilation.trace,hc.1,mul_zero,Dilation.scalar,Dilation.norm_sq,hc.2.2]
  refine ⟨rfl,PiLp.ext fun i => ?_,rfl⟩
  rw [Dilation.div,hc.2.1,PiLp.zero_apply,mul_zero]

structure Result (d : Input) (C : ℝ) (T : ℕ → ℝ) (h l : X → Sym) : Prop where
  smooth : ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ l
  elliptic : Elliptic h
  constrained : Constraints h l
  deviation : (⨆ y, ‖h y - eSym‖ₑ) ≤ ENNReal.ofReal C * d.η
  low : sum 2 h l ≤ 2 * ENNReal.ofReal C * d.η
  membership : ∀ j, Weighted.MemWeighted ⊤ j (-1/2) (fun x => h x - eSym) ∧
    Weighted.MemWeighted ⊤ j (-3/2) l
  finite : ∀ w, sum w h l < ⊤
  tame : ∀ w, 2 ≤ w → 0 < constant T w ∧ input d w < ⊤ ∧
    sum w h l ≤ ENNReal.ofReal (constant T w) * input d w

variable {c : Choices} {S : Setup c} {d : Input} {z : Fields c d.data S.s}
    {C : ℝ} {Cm T : ℕ → ℝ}

theorem all_orders (h : Guarantees S d z C Cm T) (j : ℕ) :
    Weighted.MemWeighted ⊤ j (-1/2) (fun x => scaleH z.g x - eSym) ∧
    Weighted.MemWeighted ⊤ j (-3/2) (scaleK 1 z.k) := by
  have hw : 2 ≤ j+2 := by omega
  have hf := (tame h hw).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (input_finite d hw))
  obtain ⟨hh,hl⟩ := scale_smooth h.smooth.1 h.smooth.2
  rw [sum_eq hh hl,Atoms.NormalizedWeights.size] at hf
  obtain ⟨hf₁,hf₂⟩ := ENNReal.add_lt_top.mp hf
  exact ⟨((Atoms.weightedSum_class (hh.sub contDiff_const) EventuallyEq.rfl _ _).mp hf₁).of_le
    (by omega),((Atoms.weightedSum_class hl EventuallyEq.rfl _ _).mp hf₂).of_le (by omega)⟩

theorem result (h : Guarantees S d z C Cm T) (hC : 1 ≤ C) (hT : ∀ w, 2 ≤ w → 0 < T w) :
    Result d C T (scaleH z.g) (scaleK 1 z.k) := by
  obtain ⟨hh,hl⟩ := scale_smooth h.smooth.1 h.smooth.2
  refine ⟨⟨hh,hl⟩,fun x v => h.elliptic ((4:ℝ) • x) v,
    constraints (fun x => ⟨z.trace_zero x,(z.equations x).2,(z.equations x).1⟩),?_,
    low h,all_orders h,?_,fun w hw => ⟨constant_pos (hT w hw),input_finite d hw,tame h hw⟩⟩
  · refine iSup_le fun y => ?_
    have hp : 1 ≤ Extension.Classical.p ((4:ℝ) • y) :=
      le_add_of_nonneg_right (norm_nonneg _)
    have he := (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hp
      (by norm_num : (0:ℝ) ≤ 1/2))).trans (h.decay ((4:ℝ) • y))
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_mul (zero_le_one.trans hC),ENNReal.ofReal_toReal d.finite.ne])
  · intro w
    rw [sum_eq hh hl,Atoms.NormalizedWeights.size]
    exact ENNReal.add_lt_top.mpr
      ⟨(Atoms.weightedSum_class (hh.sub contDiff_const) EventuallyEq.rfl _ _).mpr
          (all_orders h w).1,
        (Atoms.weightedSum_class hl EventuallyEq.rfl _ _).mpr (all_orders h (w-1)).2⟩

theorem physical {δ η₀ : ℝ} (W : Witness S δ) (hη : η₀ ∈ Ioo (0:ℝ) δ)
    (hd : d.η ≤ ENNReal.ofReal η₀) :
    let hw := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hη.1.trans hη.2)).mpr hη.2)
    let w := selected S d (hw.le.trans (ENNReal.ofReal_le_ofReal W.threshold.2))
    Result d W.C W.T (scaleH w.g) (scaleK 1 w.k) := by
  intro hw w
  exact result (W.bounds d hw) W.ge_one W.tame_pos

end Curvature.Initial.Physical
