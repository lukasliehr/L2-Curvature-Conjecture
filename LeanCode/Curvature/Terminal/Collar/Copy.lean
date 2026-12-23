import Curvature.Introduction.Propagation.Local.Cut
import Curvature.Registration.ProductIsometry
import Curvature.Terminal.Carrier
import Curvature.Terminal.Collar.Glue

/-!
# Developments from labelled spacetimes, in any universe

For `st:fd198-1:attach-collar`. A smooth admissible development is a labelled spacetime, and a
labelled spacetime with the right forms at time zero is a smooth admissible development. On a
closed interval it has a copy in every spacetime universe with the half space model, with the
same metric and second form of the leaves in the labels.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Propagation (CutDevelopment)
open Temporal (Leaf)
open TimeCut (Cut restricted)

universe u w

local notation "S₃" => 𝓘(ℝ,X)

variable {D : MaximalData.{u}} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]

/-- A smooth admissible development as a labelled spacetime. -/
theorem labelled_of (d : Development D I J g t ι F) (hd : d.Smooth) (ha : d.Admissible) :
    Labelled I g J.toDomain t F where
  space := d.space
  product := (d.product.smooth_representatives d.space hd d.cauchy).1
  vacuum := d.vacuum
  cauchy := d.cauchy
  complete := d.complete
  maximal := d.maximal
  asymptotic := d.asymptotic
  ends := ha

/-- A labelled spacetime with the initial forms of a datum is a development of the datum. -/
theorem Labelled.development (L : Labelled I g J.toDomain t F)
    (hg : L.parametrization.metric 0 = D.g) (hk : L.parametrization.second L.space 0 = D.k) :
    Development D I J g t (fun x => F (0,x)) F where
  space := L.space
  vacuum := L.vacuum
  boundary := L.space.boundary_eq
  cauchy := L.cauchy
  complete := L.complete
  maximal := L.maximal
  asymptotic := L.asymptotic
  product := L.parametrization
  initial _ := rfl
  initial_metric := hg
  initial_second := hk

attribute [local instance] Carrier.leafCharts Carrier.leafManifold

/-- A smooth admissible development on a closed interval has a copy in every universe with the
half space model and the same forms of the leaves in the labels. -/
theorem cut_copy (d : Development D I J g t ι F) (hd : d.Smooth) (ha : d.Admissible) {c : ℝ}
    (hc : J.carrier = Icc 0 c) : ∃ P : CutDevelopment.{u,w} D c, ∀ (v : P.J) (r : J),
      v.val = r.val → P.dev.product.metric v.val = d.product.metric r.val ∧
        P.dev.product.second P.dev.space v.val = d.product.second d.space r.val := by
  obtain ⟨N,⟨e⟩⟩ := Carrier.carrier.{w} M
  have d₁ := Carrier.development d e
  have hK : J.carrier ⊆ J.carrier := Subset.rfl
  let C := TimeCut.restrict d₁.space (K := J.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := t ∘ Carrier.back e) (K := J.toDomain) (J := J.toDomain) hK
  letI := TimeCut.leafManifold (t := t ∘ Carrier.back e) (K := J.toDomain) (J := J.toDomain) hK
  letI : MeasurableSpace (Cut (t ∘ Carrier.back e) J.toDomain) := borel _
  letI : BorelSpace (Cut (t ∘ Carrier.back e) J.toDomain) := ⟨rfl⟩
  let P : CutDevelopment.{u,w} D c := {
    Y := Cut (t ∘ Carrier.back e) J.toDomain
    J := J
    carrier := hc
    t := restricted (t ∘ Carrier.back e) J.toDomain
    g := C.metric (Carrier.metric e g)
    ι := d₁.cutInitial J
    F := d₁.product.restrict (K := J.toDomain) hK
    dev := d₁.restrict (K := J) hK
    clock := d₁.smooth_restrict (K := J) hK (Carrier.smooth d e hd)
    admissible := (Carrier.admissible d e ha).restrict (K := J) hK }
  refine ⟨P,fun v r he => ?_⟩
  obtain rfl : r = v := Subtype.ext he.symm
  exact ⟨(C.label_metric d₁.space d₁.product hK r).trans
      (Carrier.label_metric e d.product d₁.product r),
    (C.label_second d₁.space d₁.product hK r).trans (Carrier.label_second e d.space d.product r)⟩

end Curvature.Terminal.Collar
