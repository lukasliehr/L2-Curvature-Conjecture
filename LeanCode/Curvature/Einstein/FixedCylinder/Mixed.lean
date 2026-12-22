import Curvature.Einstein.FixedCylinder.Evolution

/-!
# Pointwise mixed derivatives on the common closed cylinder

The innermost derivative is a row of the first-order state. Removing
it leaves k time letters and a spatial multi-index of degree i-1-k.
Taking two extra spatial orders for point evaluation costs i+1 orders
of the initial state, also at the two time caps.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (initialMetric initialVelocity)
open Iteration (Domain size pathSize openSlab metricField timeJet Uniform Curve jets)
open Reduction (State E)
open Filled.Ordered (Word array)

variable {Λ a T B₂ R τ : ℝ} {D B : ℕ → ℝ} {h k : ConstraintFields.Field}
    {C : ℕ → ℕ → ℝ} {G : Iteration.Field E} {U : Iteration.Field State} {i : ℕ}

def mixedCost (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (B₂ : ℝ) (i : ℕ) (b : ℝ) :=
  Weighted.C₂.toReal * Filled.Ordered.bound
    (fun j m => C j m * (D (i+1) * (1+B₂)^(i+1) * b)) i 2

theorem pointwise {I : Set ℝ} {V : Iteration.Field State} (hu : Curve I ⊤ V)
    {t : ℝ} (ht : t ∈ I) (x : Domain) :
    ‖V t x‖ ≤ Weighted.C₂.toReal * size 2 (V t) := by
  have hm := hu.memSobolev 2 ht
  simpa only [size,toReal_enorm,ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top Weighted.C₂_lt_top hm.2).ne
      (hm.continuous_two_bound (hu.continuous t ht) x)

theorem mixed (hs : Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U)
    (ht : τ ∈ Ioo (0:ℝ) T) (ha : 0 ≤ a)
    (hb : ∀ j m : ℕ, pathSize (Icc (-τ) τ) m (timeJet τ j U) ≤ Filled.rates D C B₂ B j m * a)
    (hi : 1 ≤ i) (w : Word i) (s : ℝ) (h₁ : s ∈ Icc (-τ) τ) (x : Domain) :
    ‖array i (metricField G) s x w‖ ≤ mixedCost D C B₂ i (B (i+1)) * a := by
  have hΩ (t) (h : t ∈ Icc (-τ) τ) (y) : point t y ∈ openSlab T :=
    Iteration.point_mem_openSlab ⟨neg_lt_neg ht.2 |>.trans_le h.1,h.2.trans_lt ht.2⟩ y
  have he (t) (h : t ∈ Icc (-τ) τ) (y) :
      StateEquation.state (metricField G) (point t y) = U t y := by
    apply Reduction.toJet.injective
    rw [StateEquation.state_jet,hs.state _ (hΩ t h y),Iteration.inSpacetime_point]
  have hu := hs.smooth τ ht
  obtain ⟨j,β,l,hj,hw⟩ := Filled.Ordered.component ht.1 (Iteration.isOpen_openSlab T)
    hs.solves.smooth hΩ he hu hi w
  have hc := hu.timeJet_curve ht.1 j
  have hv := hc.takeJet β
  let m := 2 + Weighted.degree β
  have hq : max 2 (m+j) = i+1 := by unfold m; omega
  have hr : Filled.rates D C B₂ B j m ≤
      Filled.Ordered.bound (fun r n => C r n * (D (i+1) * (1+B₂)^(i+1) * B (i+1))) i 2 := by
    unfold Filled.rates
    rw [hq]
    have hn : m = 2+i-1-j := by unfold m; omega
    rw [hn]
    exact Filled.Ordered.le_bound (fun r n => C r n * (D (i+1) * (1+B₂)^(i+1) * B (i+1)))
      i 2 (k := j) (by omega)
  rw [hw s h₁ x,mixedCost,mul_assoc]
  refine (Reduction.row_le l _).trans ((pointwise hv h₁ x).trans
    (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
  exact (Filled.Ordered.jet_size hc 2 β h₁).trans
    ((hc.size_le_pathSize isCompact_Icc m h₁).trans
      ((hb j m).trans (mul_le_mul_of_nonneg_right hr ha)))

end Curvature.Einstein.FixedCylinder
