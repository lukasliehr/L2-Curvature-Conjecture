import Curvature.Wave.System

/-!
# Attainment of coefficient bounds

The upper bound in Proposition 18.8(1) uses the maximum of the correction
on the actual closed cone. The example speed in (4) uses the separate
maxima of the spatial matrices on the whole time cylinder.
-/

open Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T R v lam Λ : ℝ} {D : Set (Point d)}
    {x₀ : Eucl d} {U F : Point d → Eucl q}

namespace System

def maxCorrection (S : System d q) (T R v : ℝ) (x₀ : Eucl d) : ℝ :=
  sSup ((fun p => ‖S.correction T p‖) '' closedCone T R v x₀)

theorem RegularOn.maxCorrection_attains (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) :
    ∃ p ∈ closedCone T R v x₀, ‖S.correction T p‖ = S.maxCorrection T R v x₀ := by
  have hn : (closedCone T R v x₀).Nonempty :=
    ⟨_, cone_subset_closedCone (initial_mem_cone hS.t_pos.le hR v x₀)⟩
  exact ((isCompact_closedCone T R hv x₀).image_of_continuousOn
    (hS.correction_cont.norm.mono hD)).sSup_mem (hn.image _)

theorem RegularOn.maxCorrection_nonneg (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) : 0 ≤ S.maxCorrection T R v x₀ := by
  obtain ⟨p, _, hp⟩ := hS.maxCorrection_attains hR hv hD
  rw [← hp]
  exact norm_nonneg _

theorem RegularOn.maxCorrection_bound (hS : S.RegularOn T D) (_hR : 0 < R) (hv : 0 ≤ v)
    (hD : closedCone T R v x₀ ⊆ D) :
    ∀ p ∈ closedCone T R v x₀, ‖S.correction T p‖ ≤ S.maxCorrection T R v x₀ :=
  fun _ hp => le_csSup ((isCompact_closedCone T R hv x₀).bddAbove_image
    (hS.correction_cont.norm.mono hD)) (mem_image_of_mem _ hp)

def maxSpatial (S : System d q) (T R : ℝ) (x₀ : Eucl d) (j : Fin d) : ℝ :=
  sSup ((fun p => ‖S.A j p‖) '' (Icc 0 T ×ˢ closedBall x₀ R))

def cylinderSpeed (S : System d q) (lam T R : ℝ) (x₀ : Eucl d) : ℝ :=
  lam⁻¹ * ∑ j, S.maxSpatial T R x₀ j

theorem RegularOn.maxSpatial_attains (hS : S.RegularOn T D) (hR : 0 < R)
    (hD : Icc 0 T ×ˢ closedBall x₀ R ⊆ D) (j : Fin d) :
    ∃ p ∈ Icc 0 T ×ˢ closedBall x₀ R, ‖S.A j p‖ = S.maxSpatial T R x₀ j := by
  have hn : (Icc 0 T ×ˢ closedBall x₀ R).Nonempty :=
    ⟨(0, x₀), ⟨le_rfl, hS.t_pos.le⟩, mem_closedBall_self hR.le⟩
  exact ((isCompact_Icc.prod (isCompact_closedBall x₀ R)).image_of_continuousOn
    ((hS.A_reg j).cont.norm.mono hD)).sSup_mem (hn.image _)

/-- The cylinder choice of speed from Proposition 18.8(4). The coercivity
assumption is needed only on the cone for this speed. -/
theorem RegularOn.cylinderSpeed_valid (hS : S.RegularOn T D) (hR : 0 < R)
    (hD : Icc 0 T ×ˢ closedBall x₀ R ⊆ D) (hl : 0 < lam)
    (hc : ∀ p ∈ closedCone T R (S.cylinderSpeed lam T R x₀) x₀, S.CoerciveAt lam Λ p) :
    0 ≤ S.cylinderSpeed lam T R x₀ ∧
    ∀ p ∈ closedCone T R (S.cylinderSpeed lam T R x₀) x₀,
      S.SpeedAt (S.cylinderSpeed lam T R x₀) p := by
  have hv : 0 ≤ S.cylinderSpeed lam T R x₀ := by
    refine mul_nonneg (inv_nonneg.mpr hl.le) (Finset.sum_nonneg fun j _ => ?_)
    obtain ⟨p, _, hp⟩ := hS.maxSpatial_attains hR hD j
    rw [← hp]
    exact norm_nonneg _
  refine ⟨hv, fun p hp => speed_of_operator_bound (hc p hp) hv ?_⟩
  rw [cylinderSpeed, mul_inv_cancel_left₀ hl.ne']
  refine Finset.sum_le_sum fun j _ => le_csSup ?_ (mem_image_of_mem _ (closedCone_subset_cylinder hv hp))
  exact (isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image
    ((hS.A_reg j).cont.norm.mono hD)

end System

/-- Specialize an arbitrary-majorant estimate to the exact maximum. -/
theorem ConeEstimate.at_maximum (estimate : ConeEstimate d q)
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hs : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hu : S.Solves T D U F)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hr : 0 < R - v * t) :
    Real.sqrt (S.coneEnergy U R v x₀ t) ≤ Real.exp (lam⁻¹ * S.maxCorrection T R v x₀ * t) *
      (Real.sqrt (S.coneEnergy U R v x₀ 0) +
        (1 / Real.sqrt (2 * lam)) * ∫ s in (0 : ℝ)..t, forceSize F R v x₀ s) :=
  estimate hS hR hv hD hl hΛ hc hs (hS.maxCorrection_nonneg hR hv hD)
    (hS.maxCorrection_bound hR hv hD) hF hU hu t ht hr

end Curvature.Wave
