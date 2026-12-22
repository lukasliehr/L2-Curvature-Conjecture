import Curvature.Initial.AuxiliaryMetric.Density

/-!
# Auxiliary metric coefficients

Lemma `st:fd089-2:metric`. All assertions use the same normalized
pair and the same cutoff input. No continuation threshold or
phase witness is needed.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AuxiliaryMetric
open Annulus (CutoffInput Parameters)
open Annulus.Defects (Conclusion comparison)
open Extension.Classical (Choices Setup MatArray Matrix3 entries)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form)
open Sobolev (classicalGradient)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (G metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open MetricCoefficients (J)

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

structure Result (D : CutoffInput p) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ D.h ∧ ContDiff ℝ ∞ D.l ∧ ContDiff ℝ ∞ D.g ∧ ContDiff ℝ ∞ D.k
  elliptic : comparison D.h ∧ comparison D.g
  outer : ∀ x, 1 ≤ ‖x‖ → D.g x = 1 ∧ D.k x = 0
  core : ∀ x, ‖x‖ ≤ 3/4 → D.g x = D.h x ∧ D.k x = D.l x
  density : ∀ x, (2:ℝ)^(-(3:ℝ)/2) ≤ J D.g x ∧ J D.g x ≤ (2:ℝ)^((3:ℝ)/2)
  size : AuxiliaryMetric.size D.g ≤ ENNReal.ofReal (A * D.d.η.toReal)
  pointwise : ∀ x, ‖D.g x - 1‖ ≤ A * D.d.η.toReal
  one : 1 ≤ A

namespace Result
variable (h : Result D C)

theorem positive (_h : Result D C) (x : Ambient) : (D.g x).PosDef := D.positive x

theorem physical_positive (_h : Result D C) (x : Ambient) : (D.h x).PosDef :=
  AuxiliaryMetric.physical_positive D x

include h

theorem auxiliary : Inversion.Metric D.g := ⟨h.smooth.2.2.1,h.positive⟩

theorem physical : Inversion.Metric D.h := ⟨h.smooth.1,h.physical_positive⟩

theorem inverse : comparison (Inversion.G D.g) :=
  AuxiliaryMetric.inverse h.auxiliary h.elliptic.2

theorem physical_inverse : comparison (Inversion.G D.h) :=
  AuxiliaryMetric.inverse h.physical h.elliptic.1

theorem physical_density (x : Ambient) :
    (2:ℝ)^(-(3:ℝ)/2) ≤ J D.h x ∧ J D.h x ≤ (2:ℝ)^((3:ℝ)/2) :=
  AuxiliaryMetric.density h.physical h.elliptic.1 x

theorem h2 : H2real (metricError D.g) ≤ ENNReal.ofReal (C * ε) :=
  le_self_add.trans (le_self_add.trans (le_self_add.trans h.size))

theorem sup : Bounds.sup (metricError D.g) ≤ ENNReal.ofReal (C * ε) :=
  le_add_self.trans (le_self_add.trans (le_self_add.trans h.size))

theorem h1 : H1real (Low.symbols D.g) ≤ ENNReal.ofReal (C * ε) :=
  le_add_self.trans (le_self_add.trans h.size)

theorem four : eLpNorm (Low.symbols D.g) 4 volume ≤ ENNReal.ofReal (C * ε) :=
  le_add_self.trans h.size

theorem geometric :
    eLpNorm (Low.symbolLength D.g) 4 (Continuity.dV D.g) ≤ ENNReal.ofReal (2*C*ε) := by
  change eLpNorm (fun x => ‖Low.symbols D.g x‖) 4 (Continuity.dV D.g) ≤ _
  rw [eLpNorm_norm]
  refine (compare h.auxiliary h.elliptic.2 (Low.symbols D.g) 4).2.trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) h.four
  conv_rhs => rw [← Real.rpow_one 2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end Result

theorem result (h : Conclusion D C T) (hc : 1 ≤ C) (_hp : 0 < ε) (he : ε ≤ 1) :
    Result D (constant C) := by
  have hh := bound h hc he
  refine ⟨h.smooth,h.elliptic,h.outer,h.core,density (auxiliary D) h.elliptic.2,
    hh,?_,constant_one C⟩
  intro x
  have ht : ‖metricError D.g x‖ₑ ≤ ENNReal.ofReal (constant C * ε) :=
    (le_iSup (fun y => ‖metricError D.g y‖ₑ) x).trans
      (le_add_self.trans (le_self_add.trans (le_self_add.trans hh)))
  rw [← ofReal_norm,metricError_norm] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans (constant_one C))
    ENNReal.toReal_nonneg)).mp ht

theorem metric (p : Parameters S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ 1 → Result D C := by
  obtain ⟨C,T,hc,_,hh⟩ := Annulus.normalized_data p
  exact ⟨constant C,constant_one _,fun D hp he => result (hh D) hc hp he⟩

end Curvature.Initial.AuxiliaryMetric
