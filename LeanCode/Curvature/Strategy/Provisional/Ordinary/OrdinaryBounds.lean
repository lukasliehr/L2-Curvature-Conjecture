import Curvature.Strategy.Provisional.Labels

/-!
# Ordinary bounds on the two charts

Definition `st:fd152-2:ordinary-bounds`. On every face the five-term energies of the seven fields
`(χ,ζ,κ,κ̄,d,ν,k_P)` and the maximal norms `S_g` and `S_a` of `(χ,ζ,d_Pτ,μ,Bb)`, in the graph and
in the angular labels of the prefix, sum to at most `C_oη`. All magnitudes are the induced screen
lengths, and the faces have either sign, all angles and all levels, over the entire interval.
-/

open MeasureTheory Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)

variable {S Λ : ℝ}

section Fields
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere)

/-- The covector `κ = k(N,·)` on the screen. -/
def kappaField : SlotField 1 := fun p => one ((T.phase σ).jet p θ).kappa

/-- The scalar `ν = k(N,N) + N log n`. -/
def nuField : SlotField 0 := fun p => Dispersive.Rays.scalar _ ((T.phase σ).jet p θ).nu

/-- The restriction `k_P` of the second form of the slices to the screen. -/
def secondField : SlotField 2 := fun p => two ((T.phase σ).jet p θ).eta

/-- The derivative `d_Pτ` of the trace. -/
def dTauField : SlotField 1 := fun p => one (Dispersive.Rays.dTau (T.phase σ) p θ)

/-- The scalar `μ = Bτ - ντ`. -/
def massField : SlotField 0 := fun p =>
  Dispersive.Rays.scalar _ (Dispersive.Rays.mu (T.phase σ) p θ)

/-- The derivative `Bb` of the null lapse. -/
def incomingField : SlotField 0 := fun p =>
  Dispersive.Rays.scalar _ (Dispersive.Rays.Bb (T.phase σ) p θ)

/-- The screen length `|F|` of a field on the slab. -/
def fieldLength {k : ℕ} (F : SlotField k) (p : Event) : ℝ := (T.phase σ).size p θ (F p)

/-- The sum of the energies `E(F)` over `[0,r]` for `F ∈ (χ,ζ,κ,κ̄,d,ν,k_P)`. -/
def sevenEnergies (c r : ℝ) : ℝ≥0∞ :=
  faceEnergy T σ θ c r (chiField T σ θ) + faceEnergy T σ θ c r (zetaField T σ θ) +
    faceEnergy T σ θ c r (kappaField T σ θ) + faceEnergy T σ θ c r (kappaBarField T σ θ) +
      faceEnergy T σ θ c r (defectField T σ θ) + faceEnergy T σ θ c r (nuField T σ θ) +
        faceEnergy T σ θ c r (secondField T σ θ)

end Fields

/-- The sum of the norms `S(F)` over `[0,r]` for `F ∈ (χ,ζ,d_Pτ,μ,Bb)` in one chart, the `L²` norms
in the planar label of the pointwise time maxima of the screen lengths. -/
def FaceChart.fiveMaxima {T : TransportedDatum S} {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)
    (c r : ℝ) : ℝ≥0∞ :=
  C.maxNorm c r (fieldLength T σ θ (chiField T σ θ)) +
    C.maxNorm c r (fieldLength T σ θ (zetaField T σ θ)) +
      C.maxNorm c r (fieldLength T σ θ (dTauField T σ θ)) +
        C.maxNorm c r (fieldLength T σ θ (massField T σ θ)) +
          C.maxNorm c r (fieldLength T σ θ (incomingField T σ θ))

/-- **Definition** `st:fd152-2:ordinary-bounds`. The ordinary bounds with the real `C ≥ 1` and the
size `η` on every face, in both charts of the labels. -/
structure OrdinaryBounds {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
    (L : PrefixLabels h o) (C η : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), sevenEnergies T σ θ c S +
    ((L.graphChart σ θ).fiveMaxima c S + (L.angularChart σ θ).fiveMaxima c S) ≤
      ENNReal.ofReal (C*η)

namespace OrdinaryBounds

variable {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
    {L : PrefixLabels h o} {C C' η η' : ℝ} (B : OrdinaryBounds L C η)
include B

theorem mono (hC : C ≤ C') (h0 : 0 ≤ η) (hη : η ≤ η') : OrdinaryBounds L C' η' where
  one := B.one.trans hC
  bound σ θ c := (B.bound σ θ c).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul hC hη h0 (zero_le_one.trans (B.one.trans hC))))

variable (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The seven energies on a face. -/
theorem energies : sevenEnergies T σ θ c S ≤ ENNReal.ofReal (C*η) :=
  le_self_add.trans (B.bound σ θ c)

/-- The five maximal norms in the graph labels. -/
theorem graph : (L.graphChart σ θ).fiveMaxima c S ≤ ENNReal.ofReal (C*η) :=
  (le_self_add.trans le_add_self).trans (B.bound σ θ c)

/-- The five maximal norms in the angular labels. -/
theorem angular : (L.angularChart σ θ).fiveMaxima c S ≤ ENNReal.ofReal (C*η) :=
  (le_add_self.trans le_add_self).trans (B.bound σ θ c)

end OrdinaryBounds

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The ordinary bounds of prefix inputs with labels, with the size `η` of the inputs. -/
def Inputs.Ordinary (I : Inputs P D hs S d z) {hc : Compared I.toFramed Λ} (L : I.Labels hc)
    (C : ℝ) : Prop := OrdinaryBounds L C z.η

end Curvature.Strategy.Provisional
