import Curvature.Strategy.Framed.Estimates.Rules
import Curvature.Strategy.Provisional.Inputs
import Curvature.Strategy.Provisional.Broad

/-!
# Quantitative lapse bounds on the prefix

Definition `st:fd152-2:lapse-bounds`. The operator `d_e` is the spatial differential in the adapted
frame. The ambient norms use the leaf measure and the leaf length, and essential suprema in time.
The gradient of the lapse is also bounded at every point of the closed slab. On every full face
the sections `P_t` carry the induced area `dA_t`, and the lengths are the ones of the full leaf
tensors `∇n` and `∇²n`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open DivCurl (arrayNorm)
open Green.LogLapse (P)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalData (Event Sign)

variable {S d : ℝ}

/-- The length of the leaf Hessian `∇²f`, the square sum of its entries in the adapted frame. -/
def hessianSize (B : Framed S) (f : Event → ℝ) (z : Event) : ℝ :=
  arrayNorm fun p : Fin 3 × Fin 3 => B.entry (B.hess f) p.1 p.2 z

/-- On every leaf the two lengths are the intrinsic lengths of `∇f` and `∇²f`. -/
theorem leaf_lengths (B : Framed S) {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space) :
    len (B.ds f) (t,x) = (B.leaf_riemannian ht).differentialNorm (fun y => f (t,y)) x ∧
      hessianSize B f (t,x) = Green.LogLapse.P (B.leaf_riemannian ht) (fun y => f (t,y)) x :=
  ⟨(B.differential_len hf ht x).symm,(B.hessian_len hf ht x).symm⟩

section Rows
variable (G : Geometry S d)

/-- The sum `‖d_e log n‖_{L^∞(L³∩L^∞)} + ‖d_e(Tn)‖_{L^∞L²} + ‖∇n‖_∞`. The last norm is the supremum
over all points of the slab. -/
def lapseAmbient : ℝ≥0∞ :=
  G.mixed ⊤ 3 (G.ds (Real.log ∘ G.n)) + G.mixed ⊤ ⊤ (G.ds (Real.log ∘ G.n)) +
    G.mixed ⊤ 2 (G.ds (G.dT G.n)) + ⨆ z ∈ slab S, ENNReal.ofReal (len (G.ds G.n) z)

/-- The sum `‖∇n‖_{L²(P_t)} + ‖∇²n‖_{L²(P_t)} + ‖Tn‖_{L⁴(P_t)}` on the section of the face
`{v_σ = c}` at time t. -/
def lapseSection (σ : Sign) (θ : Sphere) (c t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => len (G.ds G.n) (t,x)) 2 (faceArea G.transported σ θ c t) +
    eLpNorm (fun x => hessianSize G.toFramed G.n (t,x)) 2 (faceArea G.transported σ θ c t) +
      eLpNorm (fun x => G.dT G.n (t,x)) 4 (faceArea G.transported σ θ c t)

end Rows

/-- **Definition** `st:fd152-2:lapse-bounds`. The lapse bounds with the real `C ≥ 1` and the size
`m`, on the slab and on every full face. -/
structure LapseBounds (G : Geometry S d) (C m : ℝ) : Prop where
  one : 1 ≤ C
  ambient : lapseAmbient G ≤ ENNReal.ofReal (C*m)
  sections : ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
    ⨆ t ∈ Icc 0 S, lapseSection G σ θ c t ≤ ENNReal.ofReal (C*m)

namespace LapseBounds

variable {G : Geometry S d} {C C' m m' : ℝ} (B : LapseBounds G C m)
include B

theorem mono (hC : C ≤ C') (h0 : 0 ≤ m) (hm : m ≤ m') : LapseBounds G C' m' := by
  have h : ENNReal.ofReal (C*m) ≤ ENNReal.ofReal (C'*m') := ENNReal.ofReal_le_ofReal
    (mul_le_mul hC hm h0 (zero_le_one.trans (B.one.trans hC)))
  exact ⟨B.one.trans hC,B.ambient.trans h,fun σ θ c => (B.sections σ θ c).trans h⟩

/-- The pointwise bound of the gradient of the lapse on the closed slab. -/
theorem gradient (h0 : 0 ≤ m) {z : Event} (hz : z ∈ slab S) : len (G.ds G.n) z ≤ C*m := by
  have h : ENNReal.ofReal (len (G.ds G.n) z) ≤ ENNReal.ofReal (C*m) :=
    (le_iSup₂ (f := fun z (_ : z ∈ slab S) => ENNReal.ofReal (len (G.ds G.n) z)) z hz).trans
      (le_add_self.trans B.ambient)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans B.one) h0)).mp h

/-- The bound on one section of a face. -/
theorem at_time (σ : Sign) (θ : Sphere) (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    lapseSection G σ θ c t ≤ ENNReal.ofReal (C*m) :=
  (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => lapseSection G σ θ c t) t ht).trans
    (B.sections σ θ c)

end LapseBounds

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The lapse bounds of prefix inputs, with the size `m` of the inputs. -/
def Inputs.LapseBounded (I : Inputs P D hs S d z) (C : ℝ) : Prop := LapseBounds I.toGeometry C z.m

end Curvature.Strategy.Provisional
