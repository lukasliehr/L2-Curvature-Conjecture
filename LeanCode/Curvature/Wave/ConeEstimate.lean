import Curvature.Wave.ConeLimit
import Curvature.Wave.EnergyBound
import Curvature.Wave.Rate
import Curvature.Wave.System.Extrema
import Curvature.Wave.Weighted

/-!
# Energy on the shrinking cone

Part 4, Proposition 18.8 (`sc:wave:finite-propagation`), assertion (1).
The weight vanishes up to first order on the lateral boundary. Estimate
the weighted energy first and then take its limit at the two times only.
-/

open Filter MeasureTheory Set Topology

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T R v lam Λ C : ℝ} {x₀ : Eucl d} {D : Set (Point d)}
    {U F : Point d → Eucl q}

/-- A fixed cutoff. Only the time prefix through the requested endpoint
is used. No assumption on fields in the rest of the surrounding cylinder. -/
theorem weighted_cone_estimate (n : ℕ)
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hsp : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hC : 0 ≤ C) (hbound : ∀ p ∈ closedCone T R v x₀, ‖S.correction T p‖ ≤ C)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hsol : S.Solves T D U F)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hr : 0 < R - v * t) :
    Real.sqrt (S.weightedEnergy U (coneWeight n R v x₀) t) ≤ Real.exp (lam⁻¹ * C * t) *
      (Real.sqrt (S.weightedEnergy U (coneWeight n R v x₀) 0) +
        (1 / Real.sqrt (2 * lam)) * ∫ s in (0 : ℝ)..t, forceSize F R v x₀ s) := by
  obtain ⟨hc, hd, hi⟩ := System.weighted_energy_identity n hS hv hD hU hsol ht hr
  have pos (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < R - v * s :=
    hr.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hv) _)
  have incl : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact energy_bound ht.1.le hl (mul_nonneg (inv_nonneg.mpr hl.le) hC) hc hd
    (fun s hs => System.weightedEnergy_coneWeight_nonneg n (incl hs) (pos s hs).le hl hco)
    (continuousOn_forceSize hR hv hD hF (Ioc_subset_Icc_self ht) hr)
    (fun _ _ => Real.sqrt_nonneg _)
    (fun s hs => System.weightedRate_coneWeight_le n hS hD hl hco hsp hC hbound hF hU
      (incl hs) (pos s hs) (hi s hs))

/-- The uniform estimate, stated with any nonnegative majorant of the
correction norm. The terminal time is included whenever the radius is positive. -/
theorem coneEstimate (d q : ℕ) : ConeEstimate d q := by
  intro S T R v lam Λ C x₀ D U F hS hR hv hD hl _ hco hsp hC hbound hF hU hsol t ht hr
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp
  have h₀ := tendsto_weightedEnergy hS hU hD (left_mem_Icc.mpr hS.t_pos.le)
    (show 0 < R - v * 0 by simpa using hR)
  have h₁ := tendsto_weightedEnergy hS hU hD ht hr
  exact le_of_tendsto_of_tendsto (Real.continuous_sqrt.continuousAt.tendsto.comp h₁)
    (tendsto_const_nhds.mul
      ((Real.continuous_sqrt.continuousAt.tendsto.comp h₀).add tendsto_const_nhds))
    (.of_forall fun n => weighted_cone_estimate n hS hR hv hD hl hco hsp hC hbound
      hF hU hsol ⟨hpos, ht.2⟩ hr)

/-- The coefficient in Proposition 18.8 is the attained maximum over
the closed cone. A horizontal or vertical cap can contain the maximizer. -/
theorem cone_estimate_at_maximum
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hsp : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hsol : S.Solves T D U F)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hr : 0 < R - v * t) :
    Real.sqrt (S.coneEnergy U R v x₀ t) ≤ Real.exp (lam⁻¹ * S.maxCorrection T R v x₀ * t) *
      (Real.sqrt (S.coneEnergy U R v x₀ 0) +
        (1 / Real.sqrt (2 * lam)) * ∫ s in (0 : ℝ)..t, forceSize F R v x₀ s) :=
  ConeEstimate.at_maximum (coneEstimate d q) hS hR hv hD hl hΛ hco hsp hF hU hsol t ht hr

end Curvature.Wave
