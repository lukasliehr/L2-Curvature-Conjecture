import Curvature.Geometry.NormalLapse.Slab
import Curvature.Geometry.NormalLapse.Extension

/-!
# The metric pulled back to a normal product chart

For `st:a30-smooth-trace:normal-lapse`, identify both diagonal blocks
and prove that the off-diagonal entries vanish on the allowed side.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]
    (P : Product (V := V) I g J t X)

open Chart
open Atlas (coefficients coefficients_apply)
variable [FiniteDimensional ℝ V]

namespace Product

/-- The pullback of the induced leaf metric to the label manifold. -/
def G (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (X : ℝ × N → M)
    (s : ℝ) : BilinearField S N := inducedField S I (leaf X s) g

/-- The restricted lapse, as a scalar on the label manifold. -/
def n (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (X : ℝ × N → M) (s : ℝ) (x : N) := lapse I g t (X (s,x))

def second (s : ℝ) : BilinearField S N :=
  Hypersurface.secondForm S I P.metric.toSmoothMetric (leaf X s)
    (fun x => normal I g t (X (s,x)))

omit [FiniteDimensional ℝ V] in
theorem second_apply (hs : s ∈ J.carrier) (x : N) (u v : TangentSpace S x) :
    P.second s x u v =
      -g (X (s,x)) (P.metric.toSmoothMetric.vectorDerivative (normal I g t)
        (X (s,x)) (mfderiv S I (leaf X s) x u)) (mfderiv S I (leaf X s) x v) :=
  P.metric.toSmoothMetric.level_secondForm P.clock P.timelike
    ((P.leaf_smooth hs).mdifferentiable (by simp) x) u v

include P in
theorem slice_metric (hs : s ∈ J.carrier) : IsRiemannian S (G I g X s) :=
  P.slab.slice_metric ⟨s,hs⟩

end Product

namespace Rep

variable (R : Rep I J X χ a) {A : E → Form E} {U : Set E} {p : M}

def raw (A : E → Form E) (z : ℝ × V) : Form (ℝ × V) :=
  pullForm (fderiv ℝ R.f z) (A (R.f z))

omit [ChartedSpace V N] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem raw_smooth (hA : IsMetricOn A U) :
    ContDiffOn ℝ ∞ (R.raw A) (R.D ∩ R.f ⁻¹' U) := by
  apply (Atlas.smooth_entries_iff (finBasis ℝ (ℝ × V))).mp
  intro i j
  have hd := (R.smooth.fderiv_of_isOpen R.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).mono
    (show R.D ∩ R.f ⁻¹' U ⊆ R.D from inter_subset_left)
  have hc := hA.smooth.comp (R.smooth.mono (show R.D ∩ R.f ⁻¹' U ⊆ R.D from inter_subset_left))
    inter_subset_right
  exact (hc.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply (hd.clm_apply contDiffOn_const)

include P in
theorem raw_blocks (hχ : χ ∈ maximalAtlas S ∞ N)
    (hA : MetricRepresentative I g a p A U) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hr : (s,χ x) ∈ R.D) (hu : R.f (s,χ x) ∈ U) :
    let B := R.raw A (s,χ x)
    timeBlock B = -(Product.n I g t X s x)^2 ∧
    spatialBlock B = coefficients χ (Product.G I g X s) (χ x) ∧
    diagonalBlock (timeBlock B) (spatialBlock B) = B := by
  intro B
  have hs' := R.maps s hs x hx hr
  have he := R.agrees s hs x hx hr
  rw [he] at hu
  have ht := R.time_deriv P hs hx hr
  have hv := R.space_deriv P hχ hs hx hr
  have hB (u v : ℝ × V) : B u v =
      A (extChartAt I a (X (s,x))) (fderiv ℝ R.f (s,χ x) u) (fderiv ℝ R.f (s,χ x) v) := by
    rw [← he]; rfl
  have hm (v : V) : B (time V) (space v) = 0 := by
    rw [hB,ht,hv,hA.eval hs' hu,normalVelocity,map_smul,smul_apply]
    have hdt := level_tangent_in_kernel P.clock
      ((P.leaf_smooth hs).mdifferentiable (by simp) x) (P.level s hs)
      ((differential hχ hx).symm v)
    erw [P.metric.toSmoothMetric.normal_orthogonal hdt,smul_zero]
  have hm' (v : V) : B (space v) (time V) = 0 :=
    (hA.metric.symm _ (he.symm ▸ hu) _ _).trans (hm v)
  refine ⟨?_,?_,?_⟩
  · rw [timeBlock,hB,ht,hA.eval hs' hu,normalVelocity,map_smul (g _),smul_apply,
      map_smul,normal_unit (P.timelike _),smul_eq_mul,smul_eq_mul,Product.n]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [spatialBlock_apply,hB,hv,hv,hA.eval hs' hu,coefficients_apply hχ hx]
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [diagonalBlock_apply,timeBlock,spatialBlock_apply]
    conv_rhs => rw [NormalFoliation.split v,NormalFoliation.split w]
    simp only [map_add,map_smul,add_apply,smul_apply,hm,hm',add_zero,smul_eq_mul]
    ring

end Rep
end Curvature.NormalLapse
