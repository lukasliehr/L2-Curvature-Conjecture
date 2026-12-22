import Curvature.Optical.Negative.Phase
import Curvature.Geometry.OrientedVolume
import Curvature.Measure.Coarea.Boundary
import Curvature.Geometry.CapJets

/-!
# A normal optical phase up to both caps

The data of `st:x3-098:closed-optical-data` use local smooth extensions
in product charts. The phase domain is relatively open and the two
lapses, the eikonal equality and the screen will be evaluated only on
their geometric domains. Orientation is optional.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation

namespace ClosedData

abbrev times (a c : ℝ) : Opens ℝ := ⟨Ioo a c,isOpen_Ioo⟩
def cylinder (a c : ℝ) (M : Type*) : Set (ℝ × M) := Icc a c ×ˢ univ
def includeInterior {a c : ℝ} {M : Type*} (p : times a c × M) : ℝ × M := (p.1,p.2)
def coords {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (χ : OpenPartialHomeomorph M E) (p : ℝ × M) : ℝ × E := (p.1,χ p.2)
def scalar {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (χ : OpenPartialHomeomorph M E) (u : ℝ × M → ℝ) (z : ℝ × E) := u (z.1,χ.symm z.2)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {a c : ℝ}

theorem unique (h : a < c) : UniqueDiffOn ℝ (cylinder a c E) :=
  (uniqueDiffOn_Icc h).prod uniqueDiffOn_univ

omit [TopologicalSpace M] in
theorem mem {p : ℝ × M} (h : p.1 ∈ Icc a c) : p ∈ cylinder a c M := ⟨h,mem_univ _⟩

end ClosedData

open ClosedData

/-- Smoothness up to the caps is local in time and space. The open set
`Ω` represents the phase domain after intersection with the closed slab.
The differential inequality at the faces is imposed only where U is given. -/
structure ClosedData (a c : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  lt : a < c
  ambient : Data (E := E) (times a c) M
  Ω : Set (ℝ × M)
  isOpen : IsOpen Ω
  U : ℝ × M → ℝ
  interior : Negative ambient (includeInterior ⁻¹' Ω)
  agrees : ∀ p, interior.U p = U (includeInterior p)
  positive : ∀ t ∈ Icc a c, ∀ x : M, 0 < ambient.n (t,x)
  riemannian : ∀ t ∈ Icc a c, IsRiemannian 𝓘(ℝ,E) (ambient.h t)
  lapse_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ cylinder a c M, p.2 ∈ χ.source →
    Coarea.ExtendsAt ∞ (cylinder a c E) (coords χ p) (ambient.lapseIn χ)
  spatial_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ cylinder a c M, p.2 ∈ χ.source →
    Coarea.ExtendsAt ∞ (cylinder a c E) (coords χ p) (ambient.spatialIn χ)
  phase_ext : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ p ∈ cylinder a c M ∩ Ω, p.2 ∈ χ.source →
    Coarea.ExtendsAt ∞ (cylinder a c E) (coords χ p) (scalar χ U)
  cap : ∀ p ∈ Ω, (p.1 = a ∨ p.1 = c) →
    (ambient.n p)⁻¹ * derivWithin (fun t => U (t,p.2)) (Icc a c) p.1 < 0

namespace ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)

local notation "S" => 𝓘(ℝ,E)

def domain : Set (ℝ × M) := cylinder a c M ∩ d.Ω

def TU (p : ℝ × M) : ℝ :=
  (d.ambient.n p)⁻¹ * derivWithin (fun t => d.U (t,p.2)) (Icc a c) p.1

def b (p : ℝ × M) : ℝ := -(d.TU p)⁻¹

def gradU (p : ℝ × M) : TangentSpace S p.2 :=
  gradient S (d.ambient.h p.1) (fun x => d.U (p.1,x)) p.2

def T (p : ℝ × M) : ℝ × TangentSpace S p.2 := ((d.ambient.n p)⁻¹,0)
def V (p : ℝ × M) : ℝ × TangentSpace S p.2 := (0,d.b p • d.gradU p)
def L (p : ℝ × M) : ℝ × TangentSpace S p.2 := d.T p + d.V p
def B (p : ℝ × M) : ℝ × TangentSpace S p.2 := d.T p - d.V p

/-- Optional smooth spacetime orientation on the phase domain.
A positive spatial chart can vary with the point of the domain. -/
structure Oriented (d : ClosedData a c E M) where
  basis : Basis (Fin 3) ℝ E
  fibre : ∀ p : ℝ × M, Orientation ℝ (ℝ × TangentSpace 𝓘(ℝ,E) p.2) (Fin 4)
  local_positive : ∀ p ∈ d.domain, ∃ (χ : OpenPartialHomeomorph M E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M), ∀ᶠ q in 𝓝[d.domain] p,
      ∃ hq : q.2 ∈ χ.source, (OrientedVolume.timeFirst
        (Atlas.coordinateBasis hχ hq basis)).orientation = fibre q

end ClosedData
end Curvature.Optical
