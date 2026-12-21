import Curvature.Harmonic.Exterior.Induction.Basic
import Curvature.Harmonic.Exterior.Absorption.First
import Curvature.Harmonic.FirstDifference.Interpolation
import Curvature.Calculus.ProductDerivative

/-!
# Scalar bounds on the exterior and on a compactly cut annulus

For step 3 of `st:a3-harmonic-order:coordinates`, take the largest
L² norm of a single cut-off component of order n. The finite family
contains every ordered word, so the same bound applies to each of
the three derivatives used in the L⁶ inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Calculus.ProductDerivative (Component Factor Field Word ordered)
open Weighted (exterior vol)
open RicciCoordinates (part)

namespace Induction

variable {G J : Field} {n : ℕ} {r B : ℝ} {θ f : X → ℝ} {p : ℝ≥0∞}

/-- All estimates on uncut fields concern the smaller exterior. -/
structure Lower (G J : Field) (n : ℕ) (r B : ℝ) : Prop where
  one : 1 ≤ B
  smooth : ∀ a : Factor, ContDiffOn ℝ ∞ (a.value G J) (exterior (r+1))
  two : ∀ a : Factor, a.degree ≤ n →
    eLpNorm (a.value G J) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B
  four : ∀ a : Factor, a.degree + 1 ≤ n →
    eLpNorm (a.value G J) 4 (vol (exterior (r+1))) ≤ ENNReal.ofReal B
  six : ∀ a : Factor, a.degree + 1 ≤ n →
    eLpNorm (a.value G J) 6 (vol (exterior (r+1))) ≤ ENNReal.ofReal B
  sup : ∀ a : Factor, a.degree + 2 ≤ n →
    eLpNorm (a.value G J) ⊤ (vol (exterior (r+1))) ≤ ENNReal.ofReal B

def Highest (G J : Field) (n : ℕ) (θ : X → ℝ) (H : ℝ) : Prop :=
  ∀ c : Component, ∀ I : Word, I.length = n →
    eLpNorm (θ * ordered I (c.value G J)) 2 volume ≤ ENNReal.ofReal H

theorem smaller {r s : ℝ} (h : r ≤ s) : exterior s ≤ exterior r :=
  fun _ hx => lt_of_le_of_lt h hx

theorem restrict_norm {r s : ℝ} (h : r ≤ s) (f : X → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (vol (exterior s)) ≤ eLpNorm f p (vol (exterior r)) :=
  eLpNorm_mono_measure _ (Measure.restrict_mono (smaller h) le_rfl)

theorem factor_smooth (hG : ContDiffOn ℝ ∞ G (exterior r))
    (hJ : ContDiffOn ℝ ∞ J (exterior r)) (a : Factor) :
    ContDiffOn ℝ ∞ (a.value G J) (exterior r) := by
  have hc : ContDiffOn ℝ ∞ (a.component.value G J) (exterior r) := by
    cases a.component with
    | metric i j k =>
      exact RicciCoordinates.coord_regular
        ((hG.fderiv_of_isOpen (exterior r).isOpen (m := ∞) (by simp)).clm_apply
          (contDiffOn_const (c := RicciCoordinates.axis i))) j k
    | second j k => exact RicciCoordinates.coord_regular hJ j k
  unfold Factor.value
  induction a.word with
  | nil => exact hc
  | cons i l ih => exact exterior_part_smooth ih i

theorem Lower.measurable (h : Lower G J n r B) (a : Factor) :
    AEStronglyMeasurable (a.value G J) (vol (exterior (r+1))) :=
  (h.smooth a).continuousOn.aestronglyMeasurable (exterior _).isOpen.measurableSet

theorem Lower.product_continuous (h : Lower G J n r B) (l : List Factor) :
    ContinuousOn (product G J l) (exterior (r+1)) := by
  induction l with
  | nil => exact (continuousOn_const (c := (1:ℝ))
      (s := (exterior (r+1) : Set X)))
  | cons a l ih => exact (h.smooth a).continuousOn.mul ih

theorem Lower.product_measurable (h : Lower G J n r B) (l : List Factor) :
    AEStronglyMeasurable (product G J l) (vol (exterior (r+1))) :=
  (h.product_continuous l).aestronglyMeasurable (exterior _).isOpen.measurableSet

theorem cutoff_restrict (hθ : Cutoff r θ) (f : X → ℝ) (p : ℝ≥0∞) :
    eLpNorm (θ * f) p volume = eLpNorm (θ * f) p (vol (exterior (r+1))) :=
  (eLpNorm_restrict_eq_of_support_subset ((subset_tsupport _).trans hθ.product_support)).symm

theorem cutoff_bound (hθ : Cutoff r θ) (f : X → ℝ) (p : ℝ≥0∞) :
    eLpNorm (θ * f) p volume ≤ eLpNorm f p (vol (exterior (r+1))) := by
  rw [cutoff_restrict hθ]
  apply eLpNorm_mono
  intro x
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hθ.range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ.range x).2

private def componentCode : ((Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) → Component
  | .inl (i,j,k) => .metric i j k
  | .inr (j,k) => .second j k

private theorem finite_component : Finite Component :=
  Finite.of_surjective componentCode (by
    rintro (⟨i,j,k⟩|⟨j,k⟩)
    · exact ⟨.inl (i,j,k),rfl⟩
    · exact ⟨.inr (j,k),rfl⟩)

theorem maximum (h : Lower G J n r B) (hθ : Cutoff r θ) :
    ∃ H : ℝ, 0 ≤ H ∧ Highest G J n θ H ∧
      ∃ (c : Component) (I : Word), I.length = n ∧
        ENNReal.ofReal H = eLpNorm (θ * ordered I (c.value G J)) 2 volume := by
  letI : Finite Component := finite_component
  letI : Nonempty Component := ⟨.second 0 0⟩
  let A := Component × (Fin n → Fin 3)
  let N := fun a : A => eLpNorm (θ * ordered (List.ofFn a.2) (a.1.value G J)) 2 volume
  obtain ⟨a,ha⟩ := Finite.exists_max N
  have hf : N a ≠ ⊤ := (hθ.finite (h.smooth ⟨a.1,List.ofFn a.2⟩)).2.ne
  refine ⟨(N a).toReal,ENNReal.toReal_nonneg,?_,a.1,List.ofFn a.2,List.length_ofFn,
    ENNReal.ofReal_toReal hf⟩
  intro c I hi
  rw [ENNReal.ofReal_toReal hf]
  have he : ∃ f : Fin n → Fin 3, List.ofFn f = I := by
    subst n
    exact ⟨I.get,List.ofFn_get I⟩
  obtain ⟨f,rfl⟩ := he
  exact ha (c,f)

variable {H : ℝ}

theorem Lower.three (h : Lower G J n r B) (hθ : Cutoff r θ) (hH : 0 ≤ H)
    (hh : Highest G J n θ H) (a : Factor) (ha : a.degree = n) :
    eLpNorm (θ * a.value G J) 3 volume ≤
      ENNReal.ofReal (absorptionConstant * B * Real.sqrt (1 + H)) := by
  have hb := h.one
  have hc := absorptionConstant_ge
  have h₂ := (cutoff_bound hθ _ 2).trans (h.two a ha.le)
  have h₆ := hθ.six (h.smooth a) (zero_le_one.trans hb) hH (h.two a ha.le)
    (fun i => hh a.component (i::a.word) ha)
  have hm := hθ.finite (h.smooth a)
  obtain ⟨hm',ht⟩ := RicciCoordinates.Difference.three_of_two_six hm
    ⟨hm.1,h₆.trans_lt ENNReal.ofReal_lt_top⟩
  have hb₂ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂).trans_eq
    (ENNReal.toReal_ofReal (zero_le_one.trans hb))
  have hb₆ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₆).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  rw [← ENNReal.ofReal_toReal hm'.2.ne]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (by positivity)
  refine (ht.trans (mul_le_mul hb₂ hb₆ ENNReal.toReal_nonneg (by positivity))).trans ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he : B + H ≤ B * (1+H) := by nlinarith
  calc
    _ ≤ B * (absorptionConstant * (B * (1 + H))) := by gcongr
    _ = absorptionConstant * (B ^ 2 * (1 + H)) := by ring
    _ ≤ absorptionConstant ^ 2 * (B ^ 2 * (1 + H)) := by gcongr; nlinarith
    _ = _ := by ring

end Induction
end Curvature.Harmonic.ExteriorChart
