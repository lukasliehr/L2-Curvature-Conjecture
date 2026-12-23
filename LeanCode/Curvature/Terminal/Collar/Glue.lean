import Curvature.Terminal.Collar.Cauchy
import Curvature.Terminal.Collar.Fields

/-!
# The product with two windows

For `st:fd198-1:attach-collar`, steps 2, 3 and 4. A field on `K × N` with two windows which cover
all times is a vacuum Lorentzian metric with temporal clock. Its fibres are complete maximal
Cauchy levels, its lapse tends to one on every fibre, and it has local end atlases with weighted
continuous fields. All properties of a fibre are those of a leaf of one of the two spacetimes.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open ShiftedMetric (model timeVector)
open Temporal (Leaf Parametrization Space)

local notation "S₃" => 𝓘(ℝ,X)

/-- A spacetime with a smooth normal product, complete maximal Cauchy leaves and local end
atlases. These are the conditions on an admissible normalized development which do not refer to
its initial data. -/
structure Labelled {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)] : Prop where
  space : Space I g J t
  product : NormalLapse.Product (V := X) I g J t F
  vacuum : space.slab.metric.toSmoothMetric.Vacuum
  cauchy : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s
  complete : ∀ s : J, (space.slab.slice_metric s).LengthComplete
  maximal : ∀ s : J, ∀ p : Leaf J t s,
    Initial.trace (space.slab.slice_metric s) (space.spacelike s).k p = 0
  asymptotic : ∀ s : J, ∀ ε : ℝ, 0 < ε → ∃ B : Set (Leaf J t s), IsCompact B ∧
    ∀ p : Leaf J t s, p ∉ B → |lapse I g t p.val - 1| < ε
  ends : ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
    ∃ A : space.EndAtlas U.carrier, A.WeightedContinuous

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold S₃ ∞ N] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I' ∞ M'] {J' : Time.Domain} {g' : BilinearField I' M'} {t' : M' → ℝ}
    {F' : ℝ × N → M'} {G : BilinearField model (K × N)} {A₁ A₂ : Time.Domain} {σ₁ σ₂ : ℝ}

section Cover

variable (W₁ : Window G I g J t F A₁ σ₁) (W₂ : Window G I' g' J' t' F' A₂ σ₂)
    (hc : ∀ v : K, v.val ∈ A₁.carrier ∨ v.val ∈ A₂.carrier)
include W₁ W₂ hc

theorem cover_lorentzian : IsLorentzian model G :=
  lorentzian_of_points fun z => (hc z.1).elim W₁.lorentzAt W₂.lorentzAt

variable (hG : IsLorentzian model G)
include hG

theorem cover_timelike (z : K × N) : clockSquare model G (clock K N) z < 0 :=
  (hc z.1).elim (fun h => W₁.timelike hG (⟨z.1.val,h⟩,z.2))
    fun h => W₂.timelike hG (⟨z.1.val,h⟩,z.2)

theorem cover_velocity (z : K × N) :
    normalVelocity model G (clock K N) z = (timeVector z.1,(0 : TangentSpace S₃ z.2)) :=
  (hc z.1).elim (fun h => W₁.velocity_eq hG (⟨z.1.val,h⟩,z.2))
    fun h => W₂.velocity_eq hG (⟨z.1.val,h⟩,z.2)

omit hG in
theorem cover_vacuum (hG : IsLorentzian model G) (h₁ : W₁.product.metric.toSmoothMetric.Vacuum)
    (h₂ : W₂.product.metric.toSmoothMetric.Vacuum) : hG.toSmoothMetric.Vacuum := fun z =>
  (hc z.1).elim (fun h => W₁.ricci_eq hG h₁ (⟨z.1.val,h⟩,z.2))
    fun h => W₂.ricci_eq hG h₂ (⟨z.1.val,h⟩,z.2)

end Cover

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' t' s)] [∀ s : J', IsManifold S₃ ∞ (Leaf J' t' s)]

/-- The normal parametrization of a labelled spacetime. -/
theorem Labelled.parametrization (h : Labelled I g J t F) : Parametrization I g J t F :=
  Strategy.NormalGraph.parametrization h.product

variable [T2Space N] [SecondCountableTopology N] [Nonempty N]

section Leaf

variable {A : Time.Domain} {σ : ℝ} (W : Window G I g J t F A σ) (h : Labelled I g J t F)
    (hG : IsLorentzian model G) (ht : ∀ z, clockSquare model G (clock K N) z < 0)
    (hn : ∀ z, normalVelocity model G (clock K N) z = (timeVector z.1,(0 : TangentSpace S₃ z.2)))
    {v : K} (hv : v.val ∈ A.carrier)
include W h hn hv

theorem fibre_complete : ((space hG ht).slab.slice_metric v).LengthComplete :=
  leafMap_complete (h := h.space) (P := h.parametrization) (k := space hG ht)
    (Q := identity_parametrization hG ht hn v) (r := ⟨v.val-σ,W.shift _ hv⟩)
    (W.label_metric hG ht hn v h.parametrization hv) (h.complete _)

theorem fibre_maximal (p : Leaf K (clock K N) v) :
    Initial.trace ((space hG ht).slab.slice_metric v) ((space hG ht).spacelike v).k p = 0 :=
  leafMap_trace (h := h.space) (P := h.parametrization) (k := space hG ht)
    (Q := identity_parametrization hG ht hn v) (r := ⟨v.val-σ,W.shift _ hv⟩)
    (W.label_metric hG ht hn v h.parametrization hv)
    (W.label_second hG ht hn v h.parametrization h.space hv) (h.maximal _) p

include hG ht in
theorem fibre_asymptotic (ε : ℝ) (hε : 0 < ε) : ∃ B : Set (Leaf K (clock K N) v), IsCompact B ∧
    ∀ p : Leaf K (clock K N) v, p ∉ B → |lapse model G (clock K N) p.val - 1| < ε :=
  leafMap_lapse h.space h.parametrization (space hG ht) (identity_parametrization hG ht hn v)
    (r := ⟨v.val-σ,W.shift _ hv⟩) (W.label_lapse hG v hv) (h.asymptotic _) ε hε

end Leaf

/-- Two overlapping windows give all properties of the product. -/
theorem labelled (W₁ : Window G I g J t F A₁ σ₁) (W₂ : Window G I' g' J' t' F' A₂ σ₂)
    (h₁ : Labelled I g J t F) (h₂ : Labelled I' g' J' t' F') {u : ℝ} (hu : u ∈ K.carrier)
    (hu' : u ∉ K.ends) (hl : ∀ r ∈ K.carrier, r ≤ u → r ∈ A₁.carrier)
    (hr : ∀ r ∈ K.carrier, u ≤ r → r ∈ A₂.carrier) (a : K) :
    Labelled model G K (clock K N) (points a) := by
  have hc (v : K) : v.val ∈ A₁.carrier ∨ v.val ∈ A₂.carrier :=
    (le_total v.val u).imp (hl _ v.property) (hr _ v.property)
  have hG := cover_lorentzian W₁ W₂ hc
  have ht := cover_timelike W₁ W₂ hc hG
  have hn := cover_velocity W₁ W₂ hc hG
  exact {
    space := space hG ht
    product := identity_product hG ht hn a
    vacuum := cover_vacuum W₁ W₂ hc hG h₁.vacuum h₂.vacuum
    cauchy := fun s hs => cauchy hG ht W₁ W₂ (ambient h₁.space h₁.parametrization h₁.cauchy)
      (ambient h₂.space h₂.parametrization h₂.cauchy) hu hu' hl hr hs
    complete := fun v => (hc v).elim (fibre_complete W₁ h₁ hG ht hn)
      (fibre_complete W₂ h₂ hG ht hn)
    maximal := fun v => (hc v).elim (fibre_maximal W₁ h₁ hG ht hn)
      (fibre_maximal W₂ h₂ hG ht hn)
    asymptotic := fun v => (hc v).elim (fibre_asymptotic W₁ h₁ hG ht hn)
      (fibre_asymptotic W₂ h₂ hG ht hn)
    ends := fun v => (hc v).elim (W₁.ends hG ht hn h₁.space h₁.ends)
      (W₂.ends hG ht hn h₂.space h₂.ends) }

end Curvature.Terminal.Collar
