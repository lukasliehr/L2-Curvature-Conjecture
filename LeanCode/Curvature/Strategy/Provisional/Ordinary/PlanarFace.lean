import Curvature.Optical.Planar.Bands.Mixed
import Curvature.Optical.Planar.Energy
import Curvature.Strategy.Provisional.Ordinary.GraphPaths

/-!
# The planar setting on a face of the prefix

The setting of Definition `st:planar:setting` in the labels of a transported face chart, as used in
`st:fd152-2:sharp-bounds`, `st:fd152-2:frame` and `st:fd152-2:sharp`. On the face of level `c` its
metric is the section metric `γ_t` in the labels `y`, its time connection is `D_t = ∇^P_{nL}`, that
is `γ(D_tZ_i,Z_j) = nχ(Z_i,Z_j)` for the coordinate vectors `Z_i = ∂_{y^i}X`, and its parallel frame
starts from the positive cap frame `γ(0)^{-1/2}∂_y`. Covariant screen fields on the face are read in
the coordinate vectors.
-/

open MeasureTheory Module Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign)
open Parabolic (spatialDeriv)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

namespace FaceChart

variable (C : FaceChart T σ θ)

/-- The screen vector `∑ vⁱZ_i` of the planar vector v, for `Z_i = ∂_{y^i}X`. -/
def push (p : ℝ × FaceLabels) (v : R₂) : ℝ × Space := (0,spatialDeriv C.X p (0,v))

/-- A covariant screen field on the face of level c as a field in the planar labels. Its components
in the coordinate basis are `F(Z_{i₁},…,Z_{i_k})`. -/
def planeField (c : ℝ) {k : ℕ} (F : SlotField k) : SlabField 0 k := fun p =>
  (Tensor.components Sharp.Frame.basis 0 k).symm fun ij => C.components c F p ij.2

theorem planeField_components (c : ℝ) {k : ℕ} (F : SlotField k) (p : ℝ × R₂)
    (i : Fin 0 → Fin 2) (j : Fin k → Fin 2) :
    Tensor.components Sharp.Frame.basis 0 k (C.planeField c F p) (i,j) =
      F (C.face c p) fun a => C.tangent (p.1,(c,p.2)) (j a) := by
  rw [planeField,LinearEquiv.apply_symm_apply]
  rfl

/-- The planar setting with constant K on the face of level c in the labels of the chart. The metric
is the section metric, the connection is `D_t = ∇^P_{nL}` and the frame starts from the positive cap
frame `γ(0)^{-1/2}∂_y`. The conditions (P1)-(P4) are those of `A` and `coordinates`. -/
structure PlanarSetting (c K : ℝ) where
  A : Planar.Geometry K S
  coordinates : A.Coordinates
  metric : ∀ t ∈ Icc 0 S, ∀ y v w : R₂, (A.P t).g y v w = C.metric (t,(c,y)) (0,v) (0,w)
  connection : ∀ t ∈ Icc 0 S, ∀ y v w : R₂, (A.P t).g y (A.B (t,y) v) w =
    T.slab.n (C.face c (t,y)) *
      chiField T σ θ (C.face c (t,y)) ![C.push (t,(c,y)) v,C.push (t,(c,y)) w]
  cap : ∀ y (i j : Fin 2), A.e 0 y i j = C.rootMatrix (0,(c,y)) j i

namespace PlanarSetting

variable {C} {c K : ℝ} (Q : C.PlanarSetting c K) {k : ℕ}

/-- The spatial gradient `∇_PF` of a covariant field, with the derivative slot first. -/
def gradient (F : SlabField 0 k) : SlabField 0 (k+1) := fun z =>
  Sharp.Frame.spatialGradient (Q.A.P z.1) (fun y => F (z.1,y)) z.2

/-- The energy `E_pl` of the planar norms, item (N3). It is infinite without weak derivatives. -/
def energy (F : SlabField 0 k) : ℝ≥0∞ := Q.A.energy F

/-- The block norm `𝒫 = 𝒫₂` of the planar norms, item (N4), for the heat profiles p. -/
def blocks (p : Heat.Profiles) (F : SlabField 0 k) : ℝ≥0∞ :=
  Planar.Bands.P₂ p (Q.A.toSlab Q.coordinates.density) F

/-- Two real Borel fields with the rank of `∇_PF` on the full face, the derivative slot first, with
`∇_P(nF) = D_tP + G` in the sense of distributions for the parallel components on the open cylinder
and with `E_pl(P) + 𝒫(G) ≤ M`. -/
structure Splitting (p : Heat.Profiles) (F : SlotField k) (M : ℝ) (P G : SlabField 0 (k+1)) :
    Prop where
  borel : ∀ ij, Measurable fun z => Tensor.components Sharp.Frame.basis 0 (k+1) (P z) ij
  borel_error : ∀ ij, Measurable fun z => Tensor.components Sharp.Frame.basis 0 (k+1) (G z) ij
  equation : Sobolev.HasWeakDeriv volume (Sharp.openSlab S) [(1,0)] (Q.A.entries P)
    (Q.A.entries (Q.gradient (C.planeField c fun q => T.slab.n q • F q) - G))
  bound : Q.energy P + Q.blocks p G ≤ ENNReal.ofReal M

theorem Splitting.mono {p : Heat.Profiles} {F : SlotField k} {M M' : ℝ} {P G : SlabField 0 (k+1)}
    (H : Q.Splitting p F M P G) (h : M ≤ M') : Q.Splitting p F M' P G :=
  ⟨H.borel,H.borel_error,H.equation,H.bound.trans (ENNReal.ofReal_le_ofReal h)⟩

end PlanarSetting
end FaceChart
end Curvature.Strategy.Provisional
