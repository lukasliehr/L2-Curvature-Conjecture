import Curvature.Elliptic.ReferenceChart
import Curvature.Elliptic.ReferenceChart.Bilinear
import Curvature.Elliptic.ReferenceChart.Interpolation
import Curvature.Elliptic.ReferenceChart.Comparison

/-!
# Coordinate products, interpolation and norm derivatives

Lemma `st:fd038-2:products`. The two alternative norms have
the same underlying spatial classes. Realize each as a range
of tuples of L² classes and transport the successive norm
derivatives by the resulting continuous linear equivalences,
including at both endpoints of the time interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

section Equivalence

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def change (M : V →ₗ[ℝ] Y) (A B : ℝ) (hf : ∀ u, ‖M u‖ ≤ A * ‖u‖)
    (hb : ∀ u, ‖u‖ ≤ B * ‖M u‖) : V ≃L[ℝ] LinearMap.range M := by
  have hi : Function.Injective M := by
    intro u v he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm ((hb _).trans_eq (by rw [map_sub,he,sub_self,norm_zero,mul_zero]))
      (norm_nonneg _)
  let e := LinearEquiv.ofInjective M hi
  refine e.toContinuousLinearEquivOfBounds A B hf fun v => ?_
  have h : ‖e.symm v‖ ≤ B * ‖e (e.symm v)‖ := hb _
  rwa [e.apply_symm_apply] at h

variable (T : V ≃L[ℝ] Y) {a b : ℝ} {j : ℕ∞} {u : ℝ → V} {w : ℕ → ℝ → V}

theorem hasDeriv_iff {I : Set ℝ} {t : ℝ} {v : V} :
    HasDerivWithinAt (T ∘ u) (T v) I t ↔ HasDerivWithinAt u v I t := by
  constructor
  · intro h
    have he : HasDerivWithinAt (T.symm ∘ T ∘ u) (T.symm (T v)) I t :=
      T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using he
  exact fun h => T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

theorem time_jet (hw : Time.IsJet (Icc a b) j u w) :
    Time.IsJet (Icc a b) j (T ∘ u) (fun n => T ∘ w n) :=
  ⟨fun _ ht => congrArg T (hw.base ht),
    fun n hn => T.continuous.comp_continuousOn (hw.continuous n hn),
    fun n hn t ht => T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hw.derivative n hn t ht)⟩

theorem regular_iff :
    TimeRegular a b j (T ∘ u) ↔ TimeRegular a b j u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (time_iff h.1).mp h
    refine (time_iff h.1).mpr ⟨fun n => T.symm ∘ w n,?_⟩
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using time_jet T.symm hw
  intro h
  obtain ⟨w,hw⟩ := (time_iff h.1).mp h
  exact (time_iff h.1).mpr ⟨_,time_jet T hw⟩

theorem derivative_eq (h : TimeRegular a b j u) (n : ℕ) (hn : (n : ℕ∞) ≤ j) :
    EqOn (iteratedDerivWithin n (T ∘ u) (Icc a b))
      (T ∘ iteratedDerivWithin n u (Icc a b)) (Icc a b) := by
  obtain ⟨w,hw⟩ := (time_iff h.1).mp h
  have hd := uniqueDiffOn_Icc h.1
  intro t ht
  exact ((time_jet T hw).eq_iterated hd n hn ht).symm.trans
    (congrArg T (hw.eq_iterated hd n hn ht))

end Equivalence

variable (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def squareEquiv : Space m E ≃L[ℝ] LinearMap.range (squareMap m E) :=
  change (squareMap m E) 1 (multiCost m)
    (fun u => (square_bounds u).1.trans_eq (one_mul _).symm) (fun u => (square_bounds u).2)

def rowsEquiv : Space m E ≃L[ℝ] LinearMap.range (rowsMap m E) :=
  change (rowsMap m E) (orderCost m) (multiCost m)
    (fun u => (rows_bounds u).2.trans (mul_le_mul_of_nonneg_left (square_bounds u).1
      (orderCost_nonneg _)))
    (fun u => (square_bounds u).2.trans (mul_le_mul_of_nonneg_left (rows_bounds u).1
      (multiCost_nonneg _)))

theorem squareEquiv_apply (u : Space m E) : (squareEquiv m E u).val = squareMap m E u := rfl
theorem rowsEquiv_apply (u : Space m E) : (rowsEquiv m E u).val = rowsMap m E u := rfl

theorem norm_derivatives {a b : ℝ} {j : ℕ∞} {u : ℝ → Space m E}
    (hu : TimeRegular a b j u) (n : ℕ) (hn : (n : ℕ∞) ≤ j) :
    EqOn (iteratedDerivWithin n (squareEquiv m E ∘ u) (Icc a b))
      (squareEquiv m E ∘ iteratedDerivWithin n u (Icc a b)) (Icc a b) ∧
    EqOn (iteratedDerivWithin n (rowsEquiv m E ∘ u) (Icc a b))
      (rowsEquiv m E ∘ iteratedDerivWithin n u (Icc a b)) (Icc a b) :=
  ⟨derivative_eq _ hu n hn,derivative_eq _ hu n hn⟩

end Curvature.Elliptic.ReferenceChart
