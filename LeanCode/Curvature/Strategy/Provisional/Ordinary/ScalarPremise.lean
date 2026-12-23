import Curvature.Optical.PhaseSlab.Faces
import Curvature.Strategy.Framed.Basic
import Curvature.Strategy.Provisional.Broad

/-!
# The scalar inequality on the full fixed faces

Definition `st:fd152-2:scalar-premise`. For a real scalar φ smooth on the capped product, `D(φ)` is
the supremum over all signed faces of the norm of `d_Pφ` in `L²(n dt dA_t)` plus the supremum over
all slices, the caps included, of the norm of `(e_jφ)` in `L²(dμ_t)`. The scalar premise with β
bounds the array `(∑_j (A_j)_{αγ} e_jφ)_{α<γ}` in `L²(dV)`, `dV = n dt dμ_t`, by `βD(φ)` for every φ
with finite `D(φ)`. The size zero is included.
-/

open MeasureTheory Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign)

variable {S d : ℝ}

/-- The differential `d_Pφ` of a scalar along the sections, extended by the projection. -/
def gradField (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (φ : Event → ℝ) : SlotField 1 :=
  fun p => one ((T.phase σ).gradP θ φ p)

namespace Geometry
variable (G : Geometry S d) (φ : Event → ℝ)

/-- The size `D(φ)`, with the supremum over the full signed faces and the one over the slices. -/
def testSize : ℝ≥0∞ :=
  (⨆ (σ : Sign) (θ : Sphere) (c : ℝ),
    bulkNorm G.transported σ θ c S 2 (gradField G.transported σ θ φ)) +
      ⨆ t ∈ Icc 0 S, eLpNorm (fun x => len (G.ds φ) (t,x)) 2 (G.leaf t)

/-- The independent lowered entries `A∂φ = (∑_j (A_j)_{αγ} e_jφ)_{α<γ}`. -/
def transportArray (a : Pair) (z : Event) : ℝ := ∑ j : Fin 3, G.pairs (j,a) z * G.ds φ j z

/-- The norm of `A∂φ` in `L²(dV)` in the square sum over the independent entries. -/
def transportSize : ℝ≥0∞ :=
  eLpNorm (len (G.transportArray φ)) 2 (PhaseSlab.slabVolume G.transported.slab)

/-- **Definition** `st:fd152-2:scalar-premise`. The scalar premise with the constant β. -/
def ScalarPremise (β : ℝ) : Prop :=
  ∀ φ : Event → ℝ, Slab.Smooth (Icc 0 S) φ → G.testSize φ < ⊤ →
    G.transportSize φ ≤ ENNReal.ofReal β * G.testSize φ

variable {G}

theorem ScalarPremise.mono {β β' : ℝ} (h : G.ScalarPremise β) (hβ : β ≤ β') :
    G.ScalarPremise β' := fun φ hφ hD =>
  (h φ hφ hD).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hβ) _)

/-- With a positive constant the inequality holds for all smooth functions. -/
theorem ScalarPremise.extended {β : ℝ} (h : G.ScalarPremise β) (hβ : 0 < β) {φ : Event → ℝ}
    (hφ : Slab.Smooth (Icc 0 S) φ) : G.transportSize φ ≤ ENNReal.ofReal β * G.testSize φ := by
  rcases eq_or_ne (G.testSize φ) ⊤ with hD | hD
  · rw [hD,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hβ).ne']
    exact le_top
  · exact h φ hφ hD.lt_top

end Geometry

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The scalar premise of prefix inputs, with the size β of the inputs. -/
def Inputs.Scalar (I : Inputs P D hs S d z) : Prop := I.toGeometry.ScalarPremise z.β

end Curvature.Strategy.Provisional
