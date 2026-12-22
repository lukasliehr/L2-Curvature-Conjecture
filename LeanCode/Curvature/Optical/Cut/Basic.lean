import Curvature.Optical.CutLevel
import Curvature.Optical.Contraction.Fibre
import Curvature.Optical.Surface

/-!
# Oriented optical cuts and their intrinsic derivatives

For `st:ff098-1:cut`, the level is required to be nonempty and the
orientation need only be smooth on the optical domain. The spatial
model has no preferred inner product. The free coordinates from the
embedded level use the Euclidean plane.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}

structure Oriented (f : Negative a O) where
  basis : Basis (Fin 3) ℝ E
  fibre : ∀ p : I × M, Orientation ℝ (TangentSpace A p) Slot
  local_positive : ∀ p ∈ O, ∃ (χ : OpenPartialHomeomorph M E)
    (hχ : χ ∈ maximalAtlas S ∞ M), ∀ᶠ q in 𝓝[O] p,
      ∃ hq : q ∈ (box p.1 χ).source, (coordinateBasis (box_atlas p.1 hχ) hq
        (OrientedVolume.timeFirst basis)).orientation = fibre q

structure Cut (f : Negative a O) (t : I) (v : ℝ) where
  orientation : f.Oriented
  nonempty : ((f.cutLevel t).level v).Nonempty

end Negative

namespace ClosedData

structure Cut {a c : ℝ} (d : ClosedData a c E M) {t : ℝ} (ht : t ∈ Icc a c) (v : ℝ) where
  orientation : d.Oriented
  nonempty : ((d.cutLevel ht).level v).Nonempty

end ClosedData

namespace CutLevel

variable (C : CutLevel E M) {v : ℝ}

local notation "P" => 𝓘(ℝ,Plane)

abbrev CovField (v : ℝ) (r : ℕ) := ∀ p : C.level v, Tensor (C.tangent p) 0 r

abbrev TangentField (v : ℝ) := ∀ p : C.level v, C.tangent p

theorem finite (p : C.level v) : FiniteDimensional ℝ (C.tangent p) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  exact tangent_finite P p

attribute [local instance] finite

def connection (X Y : C.TangentField v) : C.TangentField v :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  (C.riemannian v).cov X Y

def dP (f : C.level v → ℝ) (p : C.level v) : Dual ℝ (C.tangent p) :=
  letI := (C.embedded v).charted
  (mvfderiv P f p).toLinearMap

def covariant {r : ℕ} (H : C.CovField v r) (p : C.level v) (x : C.tangent p) :
    Tensor (C.tangent p) 0 r :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  Tensor.covAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (C.riemannian v).toSmoothMetric H p x

def K (p : C.level v) (e : Basis (Fin 2) ℝ (C.tangent p)) : ℝ :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  (C.riemannian v).four p (e 0) (e 1) (e 0) (e 1)

def sharp (f : C.CovField v 1) (p : C.level v) : C.tangent p :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  ((C.riemannian v).flat p).symm (Tensor.oneFormEquiv _ (f p))

def dot (H : C.CovField v 2) (f : C.CovField v 1) (p : C.level v) (x : C.tangent p) : ℝ :=
  bilinear (H p) x (C.sharp f p)

def trace (H : C.CovField v 2) (p : C.level v) : ℝ :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  let L := (C.riemannian v).flat p
  Tensor.metricPair L 0 2 (H p) (Tensor.ofBilinear L.toLinearMap)

def pairing {r : ℕ} (H G : C.CovField v r) (p : C.level v) : ℝ :=
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  Tensor.metricPair ((C.riemannian v).flat p) 0 r (H p) (G p)

def div (H : C.CovField v 2) (p : C.level v) (e : Basis (Fin 2) ℝ (C.tangent p))
    (x : C.tangent p) : ℝ :=
  ∑ i, bilinear (C.covariant H p (e i)) (e i) x

namespace Lift

variable {C} {p : C.level v} {s : Screen V} (L : C.Lift p s)

/-- Restrict every covariant slot by the embedded tangent inclusion. -/
def restrict [FiniteDimensional ℝ V] {r : ℕ} (H : Tensor V 0 r) : Tensor (C.tangent p) 0 r :=
  pull (s.plane.subtype.comp L.e.toLinearMap) r H

theorem restrict_apply [FiniteDimensional ℝ V] {r : ℕ} (H : Tensor V 0 r)
    (X : Fin r → C.tangent p) :
    value (L.restrict H) X = value H (fun i => (L.e (X i)).val) :=
  value_pull _ H X

variable [FiniteDimensional ℝ V]

def ε (o : Orientation ℝ V Slot) : LinearMap.BilinForm ℝ (C.tangent p) :=
  (Contraction.area s o).compl₁₂ L.e.toLinearMap L.e.toLinearMap

theorem ε_apply (o : Orientation ℝ V Slot) (x y : C.tangent p) :
    L.ε o x y = Bel.volume s.flat o ![s.T,s.N,(L.e x).val,(L.e y).val] :=
  Contraction.area_apply (L.e x) (L.e y)

def PositiveFrame (o : Orientation ℝ V Slot) (e : Basis (Fin 2) ℝ (C.tangent p)) : Prop :=
  Observer.OrthoFrame (C.γ v p).toBilinForm e ∧ L.ε o (e 0) (e 1) = 1

def curl (o : Orientation ℝ V Slot) (f : C.CovField v 1) (e : Basis (Fin 2) ℝ (C.tangent p)) : ℝ :=
  ∑ i, ∑ j, L.ε o (e i) (e j) * Tensor.oneFormEquiv _ (C.covariant f p (e i)) (e j)

end Lift
end CutLevel
end Curvature.Optical
