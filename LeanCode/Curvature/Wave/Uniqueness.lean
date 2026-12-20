import Curvature.Wave.Pointwise
import Curvature.Wave.System.Extrema
import Curvature.Wave.System.Coercivity

/-!
# Uniqueness from the cone estimate

Proposition 18.8(2)–(3) (`sc:wave:finite-propagation`). First recover the
solution pointwise from a zero energy integral on each open ball. Then
exhaust the relatively open cone by smaller cones, choosing coercivity
constants for the smaller compact sets only.
-/

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T R v lam Λ t : ℝ} {D : Set (Point d)}
    {x₀ : Eucl d} {U F V G : Point d → Eucl q}

theorem forceSize_eq_zero (hF : ∀ p ∈ cone T R v x₀, F p = 0) (ht : t ∈ Icc 0 T) :
    forceSize F R v x₀ t = 0 := by
  unfold forceSize
  rw [setIntegral_eq_zero_of_forall_eq_zero, Real.sqrt_zero]
  intro x hx
  rw [hF _ (mem_cone_iff.mpr ⟨ht, hx⟩), norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem coneEnergy_initial_eq_zero (S : System d q) (v : ℝ)
    (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = 0) : S.coneEnergy U R v x₀ 0 = 0 := by
  rw [System.coneEnergy, mul_zero, sub_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [System.energy, h₀ x hx]

theorem coneEnergy_nonneg (U : Point d → Eucl q) (hl : 0 < lam)
    (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p) (ht : t ∈ Icc 0 T) :
    0 ≤ S.coneEnergy U R v x₀ t :=
  setIntegral_nonneg measurableSet_ball fun _ hx =>
    (hc _ (cone_subset_closedCone (mem_cone_iff.mpr ⟨ht, hx⟩))).energy_nonneg hl U

/-- Continuity turns vanishing almost everywhere into pointwise vanishing.
The closed ball is used for integrability, the open ball for this last step. -/
theorem vanishes_on_ball (hS : S.RegularOn T D) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hU : Regular T D U) (ht : t ∈ Icc 0 T) (hz : S.coneEnergy U R v x₀ t = 0) :
    ∀ x ∈ ball x₀ (R - v * t), U (t, x) = 0 := by
  let e (x : Eucl d) := S.energy U (t, x)
  have he : ContinuousOn e (closedBall x₀ (R - v * t)) :=
    (hS.energy_reg hU).cont.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => hD (mem_closedCone_iff.mpr ⟨ht, hx⟩))
  have hi : IntegrableOn e (ball x₀ (R - v * t)) volume :=
    (he.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hn : 0 ≤ᵐ[volume.restrict (ball x₀ (R - v * t))] e :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hx =>
      (hc _ (cone_subset_closedCone (mem_cone_iff.mpr ⟨ht, hx⟩))).energy_nonneg hl U
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  have heq : EqOn e 0 (ball x₀ (R - v * t)) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball (he.mono ball_subset_closedBall)
      continuousOn_const
  intro x hx
  have hpos := (hc _ (cone_subset_closedCone (mem_cone_iff.mpr ⟨ht, hx⟩))).positiveAt hl
  have hz' : e x = 0 := heq hx
  by_contra hne
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hpos _ hne)).ne' hz'

namespace ConeEstimate

/-- Vanishing on the open cone from zero initial data and source. -/
theorem vanishes (estimate : ConeEstimate d q)
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hs : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hu : S.Solves T D U F)
    (hf : ∀ p ∈ cone T R v x₀, F p = 0) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = 0) :
    ∀ p ∈ cone T R v x₀, U p = 0 := by
  rintro ⟨t, x⟩ hp
  have ht := (mem_cone_iff.mp hp).1
  have h := estimate.at_maximum hS hR hv hD hl hΛ hc hs hF hU hu t ht (cone_radius_pos hp)
  have hf' : (∫ s in (0 : ℝ)..t, forceSize F R v x₀ s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ht.1]
    exact fun _ h' => forceSize_eq_zero hf (Icc_subset_Icc le_rfl ht.2 h')
  rw [coneEnergy_initial_eq_zero S v h₀, Real.sqrt_zero, hf', mul_zero, add_zero, mul_zero] at h
  have hz := (Real.sqrt_eq_zero (coneEnergy_nonneg U hl hc ht)).mp
    (le_antisymm h (Real.sqrt_nonneg _))
  exact vanishes_on_ball hS hD hl hc hU ht hz x (mem_cone_iff.mp hp).2

/-- The two sources need agree only on the open cone. -/
theorem unique (estimate : ConeEstimate d q)
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hs : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hu : S.Solves T D U F)
    (hG : ContinuousOn G D) (hV : Regular T D V) (hw : S.Solves T D V G)
    (hf : EqOn F G (cone T R v x₀)) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = V (0, x)) :
    EqOn U V (cone T R v x₀) := by
  have hsub := estimate.vanishes hS hR hv hD hl hΛ hc hs (hF.sub hG)
    (hU.sub hV hS.t_pos hS.relative_open) (hu.sub hw hS hU hV)
    (fun _ hp => sub_eq_zero.mpr (hf hp)) (fun x hx => sub_eq_zero.mpr (h₀ x hx))
  exact fun p hp => sub_eq_zero.mp (hsub p hp)

/-- Shrink the parameter radius around a fixed point of the open cone.
The smaller closed cone is compact and contained in the original domain. -/
theorem vanishes_relative (estimate : ConeEstimate d q)
    (hS : S.RegularOn T (cone T R v x₀)) (hv : 0 ≤ v)
    (hpos : ∀ p ∈ cone T R v x₀, S.PositiveAt p)
    (hs : ∀ p ∈ cone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F (cone T R v x₀)) (hU : Regular T (cone T R v x₀) U)
    (hu : S.Solves T (cone T R v x₀) U F)
    (hf : ∀ p ∈ cone T R v x₀, F p = 0) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = 0) :
    ∀ p ∈ cone T R v x₀, U p = 0 := by
  intro p hp
  obtain ⟨r, hr, hr', hp', hsub⟩ := exists_smaller_cone hv hp
  obtain ⟨lam, Λ, hl, hΛ, hc⟩ := hS.uniform_coercivity (isCompact_closedCone T r hv x₀)
    ⟨p, cone_subset_closedCone hp'⟩ hsub (fun _ hx => hpos _ (hsub hx))
  exact estimate.vanishes hS hr hv hsub hl hΛ hc (fun _ hx => hs _ (hsub hx)) hF hU hu
    (fun _ hx => hf _ (hsub (cone_subset_closedCone hx)))
    (fun x hx => h₀ x (ball_subset_ball hr'.le hx)) p hp'

theorem unique_relative (estimate : ConeEstimate d q)
    (hS : S.RegularOn T (cone T R v x₀)) (hv : 0 ≤ v)
    (hpos : ∀ p ∈ cone T R v x₀, S.PositiveAt p)
    (hs : ∀ p ∈ cone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F (cone T R v x₀)) (hU : Regular T (cone T R v x₀) U)
    (hu : S.Solves T (cone T R v x₀) U F)
    (hG : ContinuousOn G (cone T R v x₀)) (hV : Regular T (cone T R v x₀) V)
    (hw : S.Solves T (cone T R v x₀) V G)
    (hf : EqOn F G (cone T R v x₀)) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = V (0, x)) :
    EqOn U V (cone T R v x₀) := by
  have hsub := estimate.vanishes_relative hS hv hpos hs (hF.sub hG)
    (hU.sub hV hS.t_pos hS.relative_open) (hu.sub hw hS hU hV)
    (fun _ hp => sub_eq_zero.mpr (hf hp)) (fun x hx => sub_eq_zero.mpr (h₀ x hx))
  exact fun p hp => sub_eq_zero.mp (hsub p hp)

end ConeEstimate

/-- If the two solutions have limits at the same boundary point, the limits
agree. Taking the second field to be zero gives the vanishing statement. -/
theorem equal_limits_on_cone (hR : 0 < R) (h : EqOn U V (cone T R v x₀))
    {p : Point d} (hp : p ∈ closedCone T R v x₀) {u v' : Eucl q}
    (hu : Tendsto U (𝓝[cone T R v x₀] p) (𝓝 u))
    (hv : Tendsto V (𝓝[cone T R v x₀] p) (𝓝 v')) : u = v' := by
  have hcl : p ∈ closure (cone T R v x₀) := by rwa [closure_cone T hR]
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique (hu.congr' (eventually_mem_nhdsWithin.mono fun _ hx => h hx)) hv

end Curvature.Wave
