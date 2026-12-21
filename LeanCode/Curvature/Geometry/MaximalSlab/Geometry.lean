import Curvature.Geometry.MaximalSlab.Space
import Curvature.Geometry.Scaling
import Curvature.Measure.Coarea.Temporal.Volume

/-!
# Geometry and norms on the full leaves

The given time orientation equals the one specified by the clock.
Thus every full fibre, including an attained time face, gives the
maximal vacuum embedding used by the div–curl estimates.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

include h

theorem future_iff (p : M) (v : TangentSpace A p) :
    o.future p v ↔ Timelike g v ∧ g p (-gradient A g t p) v < 0 := by
  obtain ⟨U,Y,_,hp,_,H⟩ := o.local_reference p
  obtain ⟨ht,he⟩ := H p hp
  have hn := ((he _).mp (h.past p)).2
  have hm := (h.slab.clock_cone_iff_dt_pos _).mp hn
  exact (he v).trans (h.slab.clock_cone_iff_reference ht hm v).symm

theorem orientation_eq : h.slab.orientation = o := by
  have he : h.slab.orientation.future = o.future :=
    funext fun p => funext fun v => propext (h.future_iff p v).symm
  have H (u v : DivCurl.TimeOrientation A g) (hu : u.future = v.future) : u = v := by
    cases u
    cases v
    congr
  exact H _ _ he

theorem spacelike (s : J) :
    Hypersurface.Spacelike (E := X) g (inclusion J t s)
      (fun p => normal A g t p.val) o := by
  rw [← h.orientation_eq]
  exact h.space.spacelike s

theorem maximal_vacuum (s : J) :
    DivCurl.MaximalVacuum (E := X) g (inclusion J t s)
      (fun p => normal A g t p.val) o := by
  let B := h.spacelike s
  refine ⟨B.spatial_dim,B.ambient_dim,h.atlas,h.metric,h.vacuum,B.embedding,B.smooth,B.positive,
    B.normal_smooth,B.unit,B.normal,B.future,?_⟩
  intro p b hb
  have ht := (h.level s).maximal p
  rw [Initial.trace_components _ _ b,Initial.inverseGram] at ht
  have he : (Matrix.of fun i j => (h.level s).spatial.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using! ht


/-- The spatial acceleration, written on the actual leaf. -/
def acceleration (s : J) (p : Leaf J t s) : TangentSpace S p :=
  gradient S (inducedField S A (inclusion J t s) g)
    (fun q => Real.log (lapse A g t q.val)) p

/-- The covariant spacetime curvature along a leaf keeps all ambient slots. -/
def curvature (s : J) (p : Leaf J t s) : Tensor (TangentSpace A p.val) 0 4 :=
  h.metric.jetTensor 0 p.val

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local instance levelCountable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def volume (s : J) : Measure (Leaf J t s) := volumeMeasure (h.level s).spatial

def spaceVolume : Measure M := h.slab.dV (EuclideanSpace.basisFun (Fin 4) ℝ)

def spatialSize (s : J) {m n : ℕ} (T : ∀ p : Leaf J t s, Tensor (TangentSpace S p) m n)
    (q : ℝ≥0∞) := eLpNorm (fun p => (h.level s).spatial.tensorNorm (T p)) q (h.volume s)

def ambientSize (s : J) {m n : ℕ} (T : ∀ p : Leaf J t s, Tensor (TangentSpace A p.val) m n)
    (q : ℝ≥0∞) := eLpNorm (fun p => h.metric.observerNorm (h.slab.unit p.val) (T p)) q (h.volume s)

theorem volume_eq (s : J) :
    h.volume s = h.slab.sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) s := rfl

theorem spaceVolume_eq : h.spaceVolume =
    h.metric.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 4) ℝ) :=
  h.slab.dV_eq _ (halfSpace_boundary_null 4)

theorem caps_null : h.spaceVolume (t ⁻¹' ({a,b} : Set ℝ)) = 0 := by
  rw [← h.boundary_eq]
  exact h.slab.dV_boundary _


def v (s : J) := volumeRadius (h.level s).spatial 1

theorem v_formula (s : J) :
    h.v s = ⨅ p : Leaf J t s, ⨅ ρ : Ioc (0:ℝ) 1,
      h.volume s ((h.level s).spatial.spatialBall p ρ.val) / ENNReal.ofReal (ρ.val ^ 3) := rfl

end Curvature.MaximalSlab
