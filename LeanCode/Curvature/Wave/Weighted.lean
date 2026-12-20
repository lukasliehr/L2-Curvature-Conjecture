import Curvature.Wave.WeightedDefs
import Curvature.Wave.Weighted.Integrals
import Curvature.Wave.Pointwise

/-!
# Weighted energy identity

Proposition 18.8, `sc:wave:finite-propagation`, part04.tex lines 524–543.
The pointwise product rule separates the weighted source into the time
derivative of weighted energy density and the divergence of weighted flux.
Every flux derivative is integrable with zero integral. No regularity is
assumed for the representatives outside the relatively open system domain.
-/

open MeasureTheory Set

namespace Curvature.Wave.System

variable {d q : ℕ} (n : ℕ) {S : System d q} {T R v t₁ s : ℝ} {D : Set (Point d)}
  {x₀ : Eucl d} {U F : Point d → Eucl q}

/-- The weighted pointwise identity on the whole slice. Outside the open
ball both the weight and its derivative factor are zero. -/
theorem weightedSource_eq (hS : S.RegularOn T D) (hD : closedCone T R v x₀ ⊆ D)
    (hU : Regular T D U) (hsol : S.Solves T D U F)
    {p : Point d} (ht : p.1 ∈ Icc 0 T) (hr : 0 ≤ R - v * p.1) :
    S.weightedSource T R v x₀ U F (coneWeight n R v x₀) (coneWeightFactor n R v x₀) p =
      weightedDt T (coneWeight n R v x₀) (S.energy U) p +
      ∑ j, weightedDx (coneWeight n R v x₀) (S.flux U j) j p := by
  by_cases h : ‖p.2 - x₀‖ < R - v * p.1
  · rw [weightedSource, ← pointwise hS hU hsol (hD ⟨ht, h.le⟩),
      weightedDt, dt_coneWeight n R v x₀ hS.t_pos ht]
    simp only [weightedDx, dx_coneWeight, mul_assoc (-coneWeightFactor n R v x₀ p),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · have hout := le_of_not_gt h
    simp only [weightedSource, coneWeight_eq_zero n R v x₀ hr hout,
      coneWeightFactor_eq_zero n R v x₀ hr hout, weightedDt_eq_zero n hS.t_pos ht hr hout,
      weightedDx_eq_zero n _ hr hout, zero_mul, sub_zero, Finset.sum_const_zero, add_zero]

/-- Integrating the flux divergence eliminates it, with absolute integrability
of the source proved at the same time. -/
theorem weightedRate_eq (hS : S.RegularOn T D) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hU : Regular T D U) (hsol : S.Solves T D U F) (ht₁ : t₁ ∈ Ioc 0 T)
    (hr : 0 < R - v * t₁) (hs : s ∈ Icc 0 t₁) :
    S.weightedRate T R v x₀ U F (coneWeight n R v x₀) (coneWeightFactor n R v x₀) s =
      (∫ x, weightedDt T (coneWeight n R v x₀) (S.energy U) (s, x)) ∧
    Integrable (fun x => S.weightedSource T R v x₀ U F (coneWeight n R v x₀)
      (coneWeightFactor n R v x₀) (s, x)) volume := by
  let G := fun j x => weightedDx (coneWeight n R v x₀) (S.flux U j) j (s, x)
  have hg (j : Fin d) : Integrable (G j) volume ∧ (∫ x, G j x) = 0 :=
    integral_weightedDx n hS.relative_open hv hD ht₁ hr (hS.flux_reg hU j) j hs
  have hgi : Integrable (fun x => ∑ j, G j x) volume :=
    integrable_finsetSum _ fun j _ => (hg j).1
  have hgz : (∫ x, ∑ j, G j x) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hg j).1)]
    exact Finset.sum_eq_zero fun j _ => (hg j).2
  have hi := integrable_weightedDt n hS.relative_open hv hD ht₁ hr (hS.energy_reg hU) hs
  have heq (x : Eucl d) := weightedSource_eq n hS hD hU hsol (p := (s, x))
    ⟨hs.1, hs.2.trans ht₁.2⟩ (prefix_radius_nonneg hv hr hs)
  simp only [weightedRate, heq]
  refine ⟨?_, hi.add hgi⟩
  exact (integral_add hi hgi).trans (by rw [hgz, add_zero])

/-- The weighted identity of Proposition 18.8 on any prefix with positive
final radius. The rate is continuous up to both endpoints of the prefix. -/
theorem weighted_energy_identity (hS : S.RegularOn T D) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) (hU : Regular T D U) (hsol : S.Solves T D U F)
    (ht₁ : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁) :
    ContinuousOn (S.weightedRate T R v x₀ U F (coneWeight n R v x₀)
      (coneWeightFactor n R v x₀)) (Icc 0 t₁) ∧
    (∀ s ∈ Icc 0 t₁, HasDerivWithinAt (S.weightedEnergy U (coneWeight n R v x₀))
      (S.weightedRate T R v x₀ U F (coneWeight n R v x₀) (coneWeightFactor n R v x₀) s)
      (Icc 0 t₁) s) ∧
    ∀ s ∈ Icc 0 t₁, Integrable (fun x => S.weightedSource T R v x₀ U F (coneWeight n R v x₀)
      (coneWeightFactor n R v x₀) (s, x)) volume := by
  obtain ⟨hc, hd⟩ := integral_weightedDt n hS.relative_open hv hD ht₁ hr (hS.energy_reg hU)
  have h (s : ℝ) (hs : s ∈ Icc 0 t₁) := weightedRate_eq n hS hv hD hU hsol ht₁ hr hs
  refine ⟨hc.congr fun s hs => (h s hs).1, ?_, fun s hs => (h s hs).2⟩
  intro s hs
  rw [(h s hs).1]
  exact hd s hs

end Curvature.Wave.System
