import Curvature.ClassicalLapse.Family
import Curvature.ClassicalLapse.KineticBound.Matrices
import Curvature.ClassicalLapse.NormalFields.Regular
import Curvature.DivCurl.Notation.Geometry

/-!
# Kinetic data before any assumption of a finite normal family

For `st:fd207-2:kinetic-bound` only the second form and metric need
joint smoothness. The lapse needs spatial smoothness on each slice.
The initial and later integral bounds remain separate hypotheses.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure metricMatrix)
open Tensor (ofFormField)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)

structure Flow (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (b : ℝ) where
  pos : 0 < b
  g : ℝ → BilinearField I M
  k : ℝ → BilinearField I M
  n : ℝ → M → ℝ
  metric : ∀ t ∈ Ico 0 b, IsRiemannian I (g t)
  regular : ∀ t ∈ Ico 0 b, Tensor.RegularOn Initial.basis ∞ (ofFormField (k t)) univ
  symmetric : ∀ t ∈ Ico 0 b, ∀ x v w, k t x v w = k t x w v
  joint : ∀ χ ∈ maximalAtlas I ∞ M, ∀ i j,
    ContDiffOn ℝ ∞ (fun z : ℝ × X => metricMatrix χ (g z.1) z.2 i j) (Ico 0 b ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => metricMatrix χ (k z.1) z.2 i j) (Ico 0 b ×ˢ χ.target)
  smooth : ∀ t ∈ Ico 0 b, ContMDiff I S ∞ (n t)
  range : ∀ t ∈ Ico 0 b, ∀ x, n t x ∈ Ioc 0 1
  evolution : ∀ t ∈ Ico 0 b, ∀ x v w, HasDerivWithinAt (fun s => g s x v w)
    (-2*n t x*k t x v w) (Ico 0 b) t
  second : ∀ t, ∀ ht : t ∈ Ico 0 b, ∀ x v w, HasDerivWithinAt (fun s => k s x v w)
    (-hessian (metric t ht) (n t) x v w + n t x *
      ((metric t ht).ricciValue x v w - 2*square (g t) (k t) x v w)) (Ico 0 b) t
  momentum : ∀ t, ∀ ht : t ∈ Ico 0 b, ∀ x, Initial.divergence (metric t ht) (k t) x = 0
  subharmonic : ∀ t, ∀ ht : t ∈ Ico 0 b, ∀ x, 0 ≤ Harmonic.laplacian (metric t ht) (n t) x
  complete : (metric 0 (left_mem_Ico.mpr pos)).LengthComplete
  volume : ∀ t, ∀ ht : t ∈ Ico 0 b, volumeMeasure (metric t ht) =
    volumeMeasure (metric 0 (left_mem_Ico.mpr pos))

namespace Flow
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {b t : ℝ} (F : Flow M b)

include F in
theorem zero : (0:ℝ) ∈ Ico 0 b := left_mem_Ico.mpr F.pos

def length (t : ℝ) (x : M) : ℝ :=
  if ht : t ∈ Ico 0 b then (F.metric t ht).tensorNorm (ofFormField (F.k t) x) else 0

def rate (t : ℝ) (x : M) : ℝ :=
  derivWithin (fun s => F.length s x ^ 2) (Ico 0 b) t

theorem length_eq (ht : t ∈ Ico 0 b) (x : M) :
    F.length t x = (F.metric t ht).tensorNorm (ofFormField (F.k t) x) := dif_pos ht

theorem length_continuous (ht : t ∈ Ico 0 b) : Continuous (F.length t) :=
  (continuousOn_univ.mp ((F.metric t ht).tensorNorm_regularOn (F.regular t ht))).congr
    fun x => (F.length_eq ht x).symm

def matrix (k : BilinearField I M) {x : M} (e : Basis (Fin 3) ℝ (TangentSpace I x)) : Mat 3 :=
  Matrix.of fun i j => k x (e i) (e j)

theorem length_sq (ht : t ∈ Ico 0 b) {x : M} (e : Basis (Fin 3) ℝ (TangentSpace I x)) :
    F.length t x ^ 2 = sumSq (matrix (F.g t) e) (matrix (F.k t) e) := by
  have hg : (matrix (F.g t) e).IsSymm := Matrix.IsSymm.ext fun _ _ => (F.metric t ht).symm x _ _
  have hk : (matrix (F.k t) e).IsSymm := Matrix.IsSymm.ext fun _ _ => F.symmetric t ht x _ _
  rw [F.length_eq ht,sumSq_eq _ _ hg hk]
  exact Initial.normSq_components (F.metric t ht) (F.k t) e

omit [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
theorem matrix_chart (u : BilinearField I M) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : M} (hx : x ∈ χ.source) :
    matrix u (Curvature.Atlas.coordinateBasis hχ hx Initial.basis) = metricMatrix χ u (χ x) := by
  rw [← Harmonic.gram_metricMatrix]
  ext i j
  rw [Chart.gram_apply,Curvature.Atlas.coefficients_apply hχ hx]
  rfl

theorem length_chart {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => F.length z.1 (χ.symm z.2) ^ 2)
      (Ico 0 b ×ˢ χ.target) := by
  let G := fun z : ℝ × X => metricMatrix χ (F.g z.1) z.2
  let K := fun z : ℝ × X => metricMatrix χ (F.k z.1) z.2
  let U := Ico 0 b ×ˢ χ.target
  have hg : ContDiffOn ℝ ∞ G U := ofMatrix.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (F.joint χ hχ i j).1)
  have hk : ContDiffOn ℝ ∞ K U := ofMatrix.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (F.joint χ hχ i j).2)
  have hi : ContDiffOn ℝ ∞ (fun z => (G z)⁻¹) U := by
    intro z hz
    have hu := ((Harmonic.coordinate_metric (F.metric z.1 hz.1) hχ).pos z.2 hz.2).isUnit
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hu.unit).comp_contDiffWithinAt z (hg z hz)
  have hs : ContDiffOn ℝ ∞ (fun z => sumSq (G z) (K z)) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((RicciCoordinates.coord i j).contDiff.comp_contDiffOn (hi.mul hk)).mul
        ((RicciCoordinates.coord j i).contDiff.comp_contDiffOn (hi.mul hk))
  refine hs.congr ?_
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  rw [F.length_sq hs (Curvature.Atlas.coordinateBasis hχ (χ.map_target hy) Initial.basis),
    matrix_chart _ hχ (χ.map_target hy),matrix_chart _ hχ (χ.map_target hy),χ.right_inv hy]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private theorem from_charts {w : ℝ → M → ℝ}
    (h : ∀ χ ∈ maximalAtlas I ∞ M, ContinuousOn (fun z : ℝ × X => w z.1 (χ.symm z.2))
      (Ico 0 b ×ˢ χ.target)) :
    ContinuousOn (Function.uncurry w) (Ico 0 b ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source _ _
  let U := Ico 0 b ×ˢ χ.source
  have he : ContinuousOn (fun z : ℝ × M => (z.1,χ z.2)) U :=
    continuousOn_fst.prodMk (χ.continuousOn.comp continuousOn_snd fun _ hz => hz.2)
  have hc : ContinuousOn (Function.uncurry w) U := ((h χ hχ).comp he
    (fun z hz => ⟨hz.1,χ.map_source hz.2⟩)).congr fun z hz => by
      simp only [Function.uncurry,Function.comp_apply,χ.left_inv hz.2]
  refine (hc (t,x) ⟨ht,hx⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Prod.snd ⁻¹' χ.source,continuous_snd.continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds hx),fun _ h => ⟨h.2.1,h.1⟩⟩

theorem joint_length :
    ContinuousOn (fun z : ℝ × M => F.length z.1 z.2 ^ 2) (Ico 0 b ×ˢ univ) :=
  from_charts (w := fun s x => F.length s x ^ 2) (fun _ hχ => (F.length_chart hχ).continuousOn)

theorem joint_rate :
    ContinuousOn (Function.uncurry F.rate) (Ico 0 b ×ˢ univ) := by
  refine from_charts (fun χ hχ => ?_)
  have hr := ((time_of_joint (f := fun s y => F.length s (χ.symm y) ^ 2)
    (uniqueDiffOn_Ico _ _) χ.open_target (F.length_chart hχ)).2 0).2
  simpa only [rate,Extension.Classical.classicalPartial,← Mixed.derivs_axis,Mixed.derivs_zero]
    using hr

end Flow
end Curvature.ClassicalLapse.Kinetic
