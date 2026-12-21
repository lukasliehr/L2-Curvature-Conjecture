import Curvature.Restart.WeightedExterior.Low
import Curvature.Restart.WeightedTransport.Metric
import Curvature.Weighted.WeakCalculus.Integration

/-!
# Two integrations by parts for the lapse Hessian

All coefficients are supported in the same compact subset of
the open exterior. Only two spatial derivatives of the lapse
remain after cancellation of the third derivatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (Diff smooth_part third exchange)
open RicciCoordinates (axis)
open Sobolev (local_integration_by_parts CompactIn)

abbrev Four := Idx × Idx × Idx × Idx

def coeff (g : X → Mat) (m : X → ℝ) (i j r t : Idx) (x : X) :=
  m x * m x * (g x)⁻¹ i r * (g x)⁻¹ j t

def N (n : X → ℝ) (i j : Idx) := part i (part j n)

def correction (n A : X → ℝ) (i j r t : Idx) (x : X) :=
  part j n x * (part t A x * N n i r x - part i A x * N n r t x)

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

theorem integrable_supported {F : X → ℝ} (hf : ContinuousOn F (exterior R))
    (h : CompactIn (exterior R) F) : Integrable F (vol (exterior R)) := by
  obtain ⟨K,hK,hs,hz⟩ := h
  have ht := (hf.mono hs).integrableOn_compact (μ := volume) hK
  have hh : Integrable (K.indicator F) volume := (integrable_indicator_iff hK.measurableSet).mpr ht
  refine hh.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
  by_cases hm : x ∈ K
  · exact indicator_of_mem hm _
  · exact (indicator_of_notMem hm _).trans (hz x hx hm).symm

theorem ibp {A : X → ℝ} (ha : ContDiffOn ℝ ∞ A (exterior R))
    (hA : CompactIn (exterior R) A) (hn : ContDiffOn ℝ ∞ n (exterior R)) (i j r t : Idx) :
    (∫ x, A x * N n i j x * N n r t x ∂vol (exterior R)) =
      (∫ x, A x * N n j t x * N n i r x ∂vol (exterior R)) +
      ∫ x, correction n A i j r t x ∂vol (exterior R) := by
  have hs (f : X → ℝ) : CompactIn (exterior R) (fun x => A x * f x) := by
    obtain ⟨K,hk,hu,hz⟩ := hA
    exact ⟨K,hk,hu,fun x hx hm => mul_eq_zero_of_left (hz x hx hm) _⟩
  have hN (a b) : ContDiffOn ℝ ∞ (N n a b) (exterior R) := smooth_part (smooth_part hn b) a
  have hj := smooth_part hn j
  obtain ⟨h₁,_,e₁⟩ := local_integration_by_parts (μ := volume) (axis i) (exterior R).isOpen
    (hj.of_le (by simp)) ((ha.mul (hN r t)).of_le (by simp)) (.inr (hs _))
  obtain ⟨h₂,h₃,e₂⟩ := local_integration_by_parts (μ := volume) (axis t) (exterior R).isOpen
    ((ha.mul hj).of_le (by simp)) ((hN i r).of_le (by simp)) (.inl (hs _))
  have hi := integrable_supported ((ha.mul (hN j t)).mul (hN i r)).continuousOn
    (show CompactIn (exterior R) (fun x => A x * N n j t x * N n i r x) by
      simpa only [mul_assoc] using hs (fun x => N n j t x * N n i r x))
  have hh : (fun x => correction n A i j r t x) =ᵐ[vol (exterior R)]
      fun x => -(part j n x * part i (fun x => A x * N n r t x) x) +
        A x * part j n x * part t (N n i r) x +
        part t (fun x => A x * part j n x) x * N n i r x -
        A x * N n j t x * N n i r x := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    rw [correction,((Diff.of_smooth ha hx i).mul (Diff.of_smooth (hN r t) hx i)).2,
      ((Diff.of_smooth ha hx t).mul (Diff.of_smooth hj hx t)).2]
    unfold N
    rw [third hn hx i r t,exchange hn hx t j]
    ring
  have he : (∫ x, A x * N n i j x * N n r t x ∂vol (exterior R)) =
      ∫ x, part i (part j n) x * (A x * N n r t x) ∂vol (exterior R) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    unfold N
    ring
  rw [he,integral_congr_ae hh]
  erw [integral_sub ((h₁.neg.add h₂).add h₃) hi,
    integral_add (h₁.neg.add h₂) h₃,integral_add h₁.neg h₂,integral_neg]
  simp only [vol,N,part] at e₁ e₂ ⊢
  linarith

end Curvature.Restart.Exterior
