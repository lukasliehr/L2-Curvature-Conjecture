import Curvature.Initial.RowMultiplier.Restriction

/-!
# Insertion of a complex angular coefficient on a full spectral cap

The argument uses every measurable spectral restriction. No radial
or angular differentiability of the input is assumed. The profile of
the opposite ray is held fixed during the rectangular estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open CapArea (frame)
open CapIncrements (omega Bound)
open StructuredSymbol (Pair)
open Inversion (Amplitude)
open DiagonalCaps (Side)
open RowRadial (ray pulse quotient profile b)
open Differentiate (unit normalization)
open Bounds (Bounded)
open CapFactor (coordinates cap_coordinates measurable_coordinates maps)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) (s t : Side P.caps) (f : s.inputs) (g : t.inputs)
    {w : Sphere} (rev : Bool) {v : Amplitude} {C D U : ℝ}

theorem insert (hv : Bounded v) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : Transverse P s t v C D) (hw : w ∈ t.cap)
    (hU : 1 ≤ U) (Q : Space → Sphere → ℂ) (hm : ∀ z, Measurable (fun x => Q x z))
    (hQ : ∀ x, Bound P.caps.c U (fun y => Q x (omega P.caps (frame s.center) y))) :
    eLpNorm (fun x => ∫ ξ in s.spectral, kernel P s t f g w rev v x ξ * Q x (unit ξ))
        2 volume ≤
      ENNReal.ofReal (cost C P.caps.C₀ P.caps.c U * √(P.caps.Λ * P.caps.scale / P.d) *
        D * P.caps.Λ⁻¹ * b t g w) * ‖f.val‖ₑ := by
  let ψ := fun x => lift (fun y => Q x (omega P.caps (frame s.center) y))
  let p := coordinates P.caps (frame s.center)
  let k := kernel P s t f g w rev v
  have he (x : Space) : (∫ ξ in s.spectral, k x ξ * Q x (unit ξ)) =
      (∫ ξ in s.spectral, k x ξ * ψ x (p ξ)) := by
    refine setIntegral_congr_fun s.spectral_borel ?_
    intro ξ hξ
    exact congrArg (fun z => k x ξ * Q x z)
      (cap_coordinates P.caps (frame s.center) hξ.2).2.symm
  have hR := zero_lt_one.trans_le P.caps.radius
  change eLpNorm (fun x => ∫ ξ in s.spectral, k x ξ * Q x (unit ξ)) 2 volume ≤ _
  simp_rw [he]
  refine (Rectangular.estimate_slices (l := 0) (b := ψ) one_pos hR (zero_le_one.trans hU)
    (restriction_nonneg P s t f g w hc hd) s.spectral_borel
    (measurable_coordinates P.caps (frame s.center)) (maps P.caps s)
    (kernel_measurable P s t f g w rev v hv.measurable)
    (kernel_integrable P s t f g w rev v hv)
    (fun _ hJ hS => restricted P s t f g w rev hv hc hd ht hw hJ hS)
    (fun u _ => hm (omega P.caps (frame s.center) u.2))
    (fun x => rectangle hR.le (hQ x))).trans_eq ?_
  have hb := RowRadial.b_nonneg t g w
  have hL := P.caps.Λ_pos
  have hk := cost_nonneg hc P.caps.C₀_pos P.caps.radius hU
  rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
  unfold restrictionCost cost rectangleCost
  congr 1
  ring

end Curvature.Initial.RowMultiplier
