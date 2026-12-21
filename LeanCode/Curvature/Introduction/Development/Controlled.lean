import Curvature.Introduction.Development.Setting
import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Geometry.Temporal.Spatial.Hessian

/-!
# Low-order control for the first higher estimate

Definition 125.1 (`st:first-higher:setting`). The window is a
nonempty compact interval, possibly a singleton. The initial fibre
is at the original time zero regardless of membership in the window.
All spatial measures here are Borel measures.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def between (a b : J) : Leaf J.toDomain t a ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t b :=
  (d.slice a).symm.trans (d.slice b)

theorem slice_inverse (a : J) (p : Leaf J.toDomain t a) :
    (d.slice a).symm p = d.product.label p.val :=
  d.product.diffeo_symm_apply d.space a p

theorem between_apply (a b : J) (p : Leaf J.toDomain t a) :
    (d.between a b p).val = F (b.val,d.product.label p.val) := by
  change F (b.val,(d.slice a).symm p) = _
  rw [d.slice_inverse]

theorem between_zero (s : J) : d.between ⟨0,J.zero⟩ s = d.transport s := rfl

theorem inverse_product (p : M) :
    d.product.homeo.symm p = (⟨t p,d.space.slab.values p⟩,d.product.label p) :=
  Prod.ext (Subtype.ext (d.product.fst_inverse p)) rfl

theorem slice_differential (s : J) (x : D.M) (v : TangentSpace S x) :
    mfderiv S I (Temporal.inclusion J.toDomain t s) (d.slice s x) (mfderiv S S (d.slice s) x v) =
      mfderiv S I (Temporal.ambient F s.val) x v :=
  DFunLike.congr_fun (d.product.tangent d.space s x).symm v

include d in
theorem lapse_smooth (s : J) :
    ContMDiff S 𝓘(ℝ,ℝ) ∞ (fun p : Leaf J.toDomain t s => lapse I g t p.val) := by
  have he : (fun p : Leaf J.toDomain t s => lapse I g t p.val) =
      (fun x => lapse I g t (F (s.val,x))) ∘ (d.slice s).symm := by
    funext p
    exact congrArg (fun z : Leaf J.toDomain t s => lapse I g t z.val)
      ((d.slice s).apply_symm_apply p).symm
  rw [he]
  exact (d.product.smooth_spatial_lapse d.space s).comp (d.slice s).symm.contMDiff

def logGradient (_d : Development D I J g t ι F) (s : J) (p : Leaf J.toDomain t s) : TangentSpace S p :=
  gradient S (inducedField S I (Temporal.inclusion J.toDomain t s) g)
    (fun z => Real.log (lapse I g t z.val)) p

def logGradientLength (s : J) (p : Leaf J.toDomain t s) : ℝ :=
  Real.sqrt (inducedField S I (Temporal.inclusion J.toDomain t s) g p
    (d.logGradient s p) (d.logGradient s p))

variable [MeasurableSpace M] [BorelSpace M]

local instance leaf_countable (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem initial_volume : (volumeMeasure D.metric).map d.initialMap = d.volume ⟨0,J.zero⟩ :=
  IsometricPullback.volume_pushforward d.initialMap D.metric (d.space.slab.slice_metric ⟨0,J.zero⟩)
    d.initial_pullback.1 (EuclideanSpace.basisFun (Fin 3) ℝ)

def spatialLp (s : J) {m : ℕ} (U : Set (Leaf J.toDomain t s))
    (L : ∀ p : Leaf J.toDomain t s, Tensor (TangentSpace S p) 0 m) (q : ℝ≥0∞) :=
  eLpNorm (fun p => (d.space.slab.slice_metric s).tensorNorm (L p)) q ((d.volume s).restrict U)

def ambientLp (s : J) {m : ℕ} (U : Set (Leaf J.toDomain t s))
    (L : ∀ p : Leaf J.toDomain t s, Tensor (TangentSpace I p.val) 0 m) (q : ℝ≥0∞) :=
  eLpNorm (fun p => d.space.slab.metric.observerNorm (d.space.slab.unit p.val) (L p)) q
    ((d.volume s).restrict U)

def lowOrder (s : J) : ℝ≥0∞ :=
  let γ := d.space.slab.slice_metric s
  let k := Tensor.ofFormField (d.space.spacelike s).k
  d.spatialLp s univ (Tensor.covariantDerivative Initial.basis γ.toSmoothMetric k) 2 +
    d.spatialLp s univ k 4 ^ 2 + d.spatialLp s univ (γ.ricciJetTensor 0) 2

structure Controlled (K v A : ℝ) (U : Set J) : Prop where
  nonempty : U.Nonempty
  compact : IsCompact U
  interval : U.OrdConnected
  curvature : d.Provisional K v U
  acc : 0 ≤ A
  intrinsic : ∀ s ∈ U, d.lowOrder s ≤ ENNReal.ofReal (11*K)
  lapse : ∀ s ∈ U, ∀ p : Leaf J.toDomain t s, Curvature.lapse I g t p.val ≤ 1
  gradient : ∀ s ∈ U, eLpNorm (d.logGradientLength s) ⊤ (d.volume s) ≤ ENNReal.ofReal A

end Curvature.Development
