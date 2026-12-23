import Curvature.Coulomb.Data.Coordinate
import Curvature.Introduction.Development.Controlled
import Curvature.Measure.MetricWeights.Cartesian
import Curvature.Strategy.NormalGraph.SpaceData
import Curvature.Terminal.Relabel
import Curvature.Weighted.Spaces

/-!
# Initial coordinate data

Definition `st:fm198-1:physical-data`, item (1). Initial coordinate data are a complete maximal
vacuum datum with a global chart x onto `ℝ³`, whose Cartesian components satisfy a uniform
comparison, the weighted memberships `g₀ - e ∈ H²_{-1/2}` and `k₀ ∈ H¹_{-3/2}`, and
`D_x g₀, k₀ ∈ H^q(dx)` for every q. The chart identifies the labels with `ℝ³`. A development of the
datum is then a development of the pair of coordinate fields on `ℝ³`, with product
`(t,z) ↦ X(t,x⁻¹(z))` and leaf maps `X_t ∘ x⁻¹`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal

open Coulomb (Mat₃)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)
open Weighted (MemWeighted MemSobolev)

universe u

local notation "S₃" => 𝓘(ℝ,X)

/-- The Cartesian components `B(∂_i,∂_j)` of a field of forms on `ℝ³`. -/
def components (B : BilinearField 𝓘(ℝ,X) X) (y : X) : Mat₃ :=
  Matrix.of fun i j => B y (axis i) (axis j)

/-- The bounds for the Cartesian components of a metric g and a second form k on `ℝ³`. The weight is
`(1+|x|²)^{1/2}` and all derivatives are weak derivatives of classes for the Lebesgue measure. -/
structure CartesianBounds (g k : BilinearField 𝓘(ℝ,X) X) (Λ : ℝ) : Prop where
  one_le : 1 ≤ Λ
  comparable : MetricWeights.Comparable g Λ
  metric_weighted : MemWeighted ⊤ 2 (-1/2) fun y => components g y - 1
  second_weighted : MemWeighted ⊤ 1 (-3/2) (components k)
  gradient : ∀ q : ℕ, MemSobolev ⊤ q (classicalGradient (components g))
  second : ∀ q : ℕ, MemSobolev ⊤ q (components k)

/-- **Definition** `st:fm198-1:physical-data`, item (1): the global chart x and the bounds in its
coordinates. The datum `(Σ,g₀,k₀)` is complete, maximal and vacuum, and x is a diffeomorphism of
its labels onto `ℝ³` with the usual topology and atlas. -/
structure InitialCoordinates (D : MaximalData.{u}) (Λ₀ : ℝ) where
  x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X
  bounds : CartesianBounds (inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) x.symm D.g)
    (inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) x.symm D.k) Λ₀

/-- A datum on `ℝ³` with these bounds is initial coordinate data for the identity chart. -/
def _root_.Curvature.Strategy.NormalGraph.SpaceData.initialCoordinates
    {g k : BilinearField 𝓘(ℝ,X) X} (h : SpaceData g k) {Λ₀ : ℝ} (hb : CartesianBounds g k Λ₀) :
    InitialCoordinates h.datum Λ₀ where
  x := Diffeomorph.refl S₃ X ∞
  bounds := by
    have he (B : BilinearField 𝓘(ℝ,X) X) :
        inducedField S₃ S₃ (Diffeomorph.refl S₃ X ∞).symm B = B := by
      funext y
      ext v w
      rw [inducedField_apply]
      change B y (mfderiv S₃ S₃ id y v) (mfderiv S₃ S₃ id y w) = _
      rw [mfderiv_id]
      rfl
    change CartesianBounds (inducedField S₃ S₃ _ g) (inducedField S₃ S₃ _ k) Λ₀
    rwa [he,he]

namespace InitialCoordinates

variable {D : MaximalData.{u}} {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀)

/-- The metric in the coordinates x. -/
abbrev g : BilinearField 𝓘(ℝ,X) X := inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) C.x.symm D.g

/-- The second form in the coordinates x. -/
abbrev k : BilinearField 𝓘(ℝ,X) X := inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) C.x.symm D.k

/-- The coordinate fields are complete maximal vacuum data on `ℝ³`. -/
theorem space : SpaceData C.g C.k where
  metric := Relabel.metric D C.x.symm
  complete := Relabel.complete D C.x.symm
  regular := Relabel.regular D C.x.symm
  symmetric := (Relabel.datum D C.x.symm).symmetric
  constraints := (Relabel.datum D C.x.symm).constraints

theorem space_datum : C.space.datum = Relabel.datum D C.x.symm := rfl

/-- The coordinate fields with the identity chart are initial coordinate data. -/
def cartesian : InitialCoordinates C.space.datum Λ₀ := C.space.initialCoordinates C.bounds

/-- The intrinsic sizes are the same in the coordinates. -/
theorem size (m : ℕ) : C.space.datum.P m = D.P m := Relabel.size D C.x.symm m

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {t : M → ℝ}

/-- The coordinate product `(t,z) ↦ X(t,x⁻¹(z))`. -/
def product (F : ℝ × D.M → M) (z : ℝ × X) : M := F (z.1,C.x.symm z.2)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

include d in
/-- A development of the datum in the coordinates x: the spacetime is the same, the labels are
`ℝ³`, and the product is the coordinate product. -/
theorem development : Development C.space.datum I J g t (fun z : X => ι (C.x.symm z))
    (C.product F) := Relabel.development d C.x.symm

theorem development_smooth : (C.development d).Smooth ↔ d.Smooth := Iff.rfl

theorem development_admissible : (C.development d).Admissible ↔ d.Admissible := Iff.rfl

/-- The leaf map `X_s ∘ x⁻¹` onto the full fibre. -/
def leafMap (s : J) : X ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ Leaf J.toDomain t s := C.x.symm.trans (d.slice s)

/-- The leaf maps are the corestrictions of the coordinate product to the fibres, their inverses
are `x ∘ pr₂ ∘ X⁻¹` on the fibre, and at time zero the ambient map is `ι ∘ x⁻¹`. -/
theorem leafMap_spec (s : J) :
    (∀ z, (C.leafMap d s z).val = C.product F (s,z)) ∧
    (∀ p, (C.leafMap d s).symm p = C.x (d.product.label p.val)) ∧
    (∀ z, (C.leafMap d ⟨0,J.zero⟩ z).val = ι (C.x.symm z)) ∧
    (C.development d).slice s = C.leafMap d s :=
  ⟨fun _ => rfl,fun p => congrArg C.x (d.slice_inverse s p),
    fun z => d.initial (C.x.symm z),Diffeomorph.ext fun _ => rfl⟩

end InitialCoordinates

end Curvature.Terminal
