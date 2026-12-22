import Curvature.Optical.Cut.ClosedVolume
import Curvature.Optical.Contraction
import Curvature.Optical.ClosedData.Torsion

/-!
# The oriented area and the restrictions of ambient tensors to a cut

For `st:ff098-1:cut`, the area form inserts T and V in this order.
The closed-slab formula agrees with the coordinate formula in every
positively oriented product chart through the point.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation OrientedVolume Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Negative.Cut

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} (K : f.Cut t v)

def ε (p : (f.cutLevel t).level v) : LinearMap.BilinForm ℝ ((f.cutLevel t).tangent p) :=
  letI := tangent_finite A (t,p.val)
  (f.cutLift t p).ε (K.orientation.fibre (t,p.val))

def PositiveFrame (p : (f.cutLevel t).level v)
    (e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p)) : Prop :=
  Observer.OrthoFrame ((f.cutLevel t).γ v p).toBilinForm e ∧ K.ε p (e 0) (e 1) = 1

theorem ε_apply (p : (f.cutLevel t).level v) (x y : (f.cutLevel t).tangent p) :
    K.ε p x y = f.volume K.orientation (t,p.val)
      ![a.T (t,p.val),f.V (t,p.val),(0,(f.cutLevel t).inclusion p x),
        (0,(f.cutLevel t).inclusion p y)] := by
  letI := tangent_finite A (t,p.val)
  rw [ε,CutLevel.Lift.ε_apply,f.cutLift_apply,f.cutLift_apply]
  rfl

def restrict (_K : f.Cut t v) {r : ℕ} (H : Tensor.Field (ℝ × E) (I × M) 0 r) :
    (f.cutLevel t).CovField v r := fun p =>
  letI := tangent_finite A (t,p.val)
  (f.cutLift t p).restrict (H (t,p.val))

def chi := K.restrict f.chi
def chiBar := K.restrict f.chiBar
def kappa := K.restrict f.kappa
def zeta := K.restrict f.zeta
def tau := (f.cutLevel t).trace K.chi
def tauBar := (f.cutLevel t).trace K.chiBar
def b (_K : f.Cut t v) (p : (f.cutLevel t).level v) := f.b (t,p.val)

def curl (H : (f.cutLevel t).CovField v 1) (p : (f.cutLevel t).level v)
    (e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p)) : ℝ :=
  letI := tangent_finite A (t,p.val)
  (f.cutLift t p).curl (K.orientation.fibre (t,p.val)) H e

end Negative.Cut

namespace ClosedData.Cut

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} (K : d.Cut ht v)
    {χ : OpenPartialHomeomorph M E}

def ε (p : (d.cutLevel ht).level v) : LinearMap.BilinForm ℝ ((d.cutLevel ht).tangent p) :=
  letI := tangent_finite S p.val
  (d.cutLift ht p).ε (K.orientation.fibre (t,p.val))

def PositiveFrame (p : (d.cutLevel ht).level v)
    (e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)) : Prop :=
  Observer.OrthoFrame ((d.cutLevel ht).γ v p).toBilinForm e ∧ K.ε p (e 0) (e 1) = 1

theorem ε_apply (p : (d.cutLevel ht).level v) (x y : (d.cutLevel ht).tangent p) :
    K.ε p x y = d.volume K.orientation (t,p.val) (d.cut_mem ht p)
      ![d.T (t,p.val),d.V (t,p.val),(0,(d.cutLevel ht).inclusion p x),
        (0,(d.cutLevel ht).inclusion p y)] := by
  letI := tangent_finite S p.val
  exact (d.cutLift ht p).ε_apply _ _ _

def restrict (_K : d.Cut ht v) {r : ℕ}
    (H : ∀ q : ℝ × M, q ∈ d.domain → Tensor (ℝ × TangentSpace S q.2) 0 r) :
    (d.cutLevel ht).CovField v r := fun p =>
  letI := tangent_finite S p.val
  (d.cutLift ht p).restrict (H (t,p.val) (d.cut_mem ht p))

def chi := K.restrict d.chi
def chiBar := K.restrict d.chiBar
def kappa := K.restrict d.kappa
def zeta := K.restrict d.zeta
def tau := (d.cutLevel ht).trace K.chi
def tauBar := (d.cutLevel ht).trace K.chiBar
def b (_K : d.Cut ht v) (p : (d.cutLevel ht).level v) := d.b (t,p.val)

def curl (H : (d.cutLevel ht).CovField v 1) (p : (d.cutLevel ht).level v)
    (e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)) : ℝ :=
  letI := tangent_finite S p.val
  (d.cutLift ht p).curl (K.orientation.fibre (t,p.val)) H e

def PositiveChart (p : (d.cutLevel ht).level v) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hx : p.val ∈ χ.source) : Prop :=
  (timeFirst (coordinateBasis hχ hx K.orientation.basis)).orientation =
    K.orientation.fibre (t,p.val)

theorem positive_chart (p : (d.cutLevel ht).level v) :
    ∃ (χ : OpenPartialHomeomorph M E) (hχ : χ ∈ maximalAtlas S ∞ M)
      (hx : p.val ∈ χ.source), K.PositiveChart p hχ hx := by
  have hp := d.cut_mem ht p
  obtain ⟨χ,hχ,h⟩ := K.orientation.local_positive _ hp
  exact ⟨χ,hχ,h.self_of_nhdsWithin hp⟩

theorem ε_in_chart (p : (d.cutLevel ht).level v) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hx : p.val ∈ χ.source) (ho : K.PositiveChart p hχ hx) (x y : (d.cutLevel ht).tangent p) :
    K.ε p x y = (d.cutLiftIn ht p hχ hx).ε (timeFirst K.orientation.basis).orientation x y := by
  let b := timeFirst K.orientation.basis
  have he : LinearMap.BilinForm.toMatrix b (d.flatIn hχ (d.cut_mem ht p) hx).toLinearMap =
      Matrix.of fun i j => d.metricIn χ (coords χ (t,p.val)) (b i) (b j) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.of_apply]
    rfl
  rw [K.ε_apply,d.volume_chart K.orientation hχ (d.cut_mem ht p) hx ho,
    CutLevel.Lift.ε_apply,Bel.volume_eq _ (rfl : b.orientation = b.orientation),
    Bel.volumeIn,AlternatingMap.smul_apply,smul_eq_mul]
  change _ = Real.sqrt |(LinearMap.BilinForm.toMatrix b
    (d.flatIn hχ (d.cut_mem ht p) hx).toLinearMap).det| * _
  rw [he]
  rfl

end ClosedData.Cut
end Curvature.Optical
