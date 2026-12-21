import Curvature.Introduction.Propagation.Observer
import Curvature.Introduction.Propagation.Graph.Coordinates
import Curvature.Harmonic.TensorComparison

/-!
# Upper volume density of a spacelike graph

The metric in a graph parametrization has three positive eigenvalues.
For `st:fe001-1:graph-observer`, an upper bound suffices. No uniform
lower bound on the spacelike graph metric is assumed.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)


open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Propagation

private theorem graph_quadratic {B : Chart.Form Target} {d : X →L[ℝ] ℝ}
    (hB : ‖B‖ ≤ 8) (hd : ‖d‖ ≤ 1) (v : X) :
    B (point (d v) v) (point (d v) v) ≤ 16 * ‖v‖ ^ 2 := by
  let w := point (d v) v
  have hd' : ‖d v‖ ≤ ‖v‖ := (d.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans (one_mul _).le)
  have he : ‖w‖ ^ 2 = ‖d v‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp [w]
  calc
    B w w ≤ ‖B w w‖ := Real.le_norm_self _
    _ ≤ ‖B w‖ * ‖w‖ := (B w).le_opNorm _
    _ ≤ 8 * ‖w‖ * ‖w‖ :=
      mul_le_mul_of_nonneg_right ((B.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg w))) (norm_nonneg _)
    _ = 8 * (‖d v‖ ^ 2 + ‖v‖ ^ 2) := by rw [← he,mul_assoc,sq]
    _ ≤ 8 * (‖v‖ ^ 2 + ‖v‖ ^ 2) := by gcongr
    _ = 16 * ‖v‖ ^ 2 := by ring

open Harmonic in
private theorem density_upper {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] {γ : BilinearField S N} {χ : OpenPartialHomeomorph N X}
    (hγ : IsRiemannian S γ) (hχ : χ ∈ maximalAtlas S ∞ N)
    {x : X} (hx : x ∈ χ.target)
    (hb : ∀ v, Atlas.coefficients χ γ x v v ≤ 16 * ‖v‖ ^ 2) :
    (MetricCoordinates.fromAtlas hχ).density (EuclideanSpace.basisFun (Fin 3) ℝ) γ x ≤ 64 := by
  rw [density_eq_sqrt_det hγ hχ hx]
  have hA := (coordinate_metric hγ hχ).pos x hx
  obtain ⟨e,l,_,_,he,hl⟩ :=
    LimitBackground.symmetric_spectrum (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  have hh := hl 0 16 fun v => by
    refine ⟨?_,by rw [metric_quadratic]; exact hb v⟩
    rw [zero_mul]
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  rw [he]
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => (hh i).1)
    (fun i _ => (hh i).2)).trans ?_
  norm_num

end Propagation

namespace Temporal.Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable {Y : M → Target} {U : Set M} {G : Target → Chart.Form Target} {V : Set Target}
variable {f : X → ℝ}
include h

omit [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem graph_velocity (s : J) {χ : OpenPartialHomeomorph (Leaf J t s) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s))
    (hU : IsOpen U) (hV : MapsTo (inclusion J t s) χ.source U)
    (hy : ContMDiffOn I D₄ ∞ Y U)
    (hf : ContDiffOn ℝ ∞ f χ.target)
    (he : ∀ x ∈ χ.target, Y (χ.symm x).val = point (f x) x)
    {x : X} (hx : x ∈ χ.target) (v : X) :
    mvfderiv I Y (χ.symm x).val
      (mfderiv S I (inclusion J t s) (χ.symm x) (mfderiv S S χ.symm x v)) =
      point (fderiv ℝ f x v) v := by
  let φ := inclusion J t s ∘ χ.symm
  have hφ := (h.slab.smooth s).mdifferentiable (by simp) (χ.symm x)
  have hψ := (contMDiffAt_symm_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)
  have hY := (hy.contMDiffAt (hU.mem_nhds (hV (χ.map_target hx)))).mdifferentiableAt (by simp)
  have hval : Y ∘ φ =ᶠ[𝓝 x] Einstein.spacetime ∘ fun z => (f z,z) :=
    (χ.open_target.eventually_mem hx).mono he
  have hh := mfderiv_comp_apply x hY (hφ.comp x hψ) v
  have hd := ((hf.contDiffAt (χ.open_target.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [hval.mfderiv_eq (I := S) (I' := D₄),mfderiv_eq_fderiv,
    mfderiv_comp_apply x hφ hψ] at hh
  exact hh.symm.trans (DFunLike.congr_fun (Einstein.spacetime.hasFDerivAt.comp x hd).fderiv v)

theorem graph_density (s : J) {χ : OpenPartialHomeomorph (Leaf J t s) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s))
    (hU : IsOpen U) (hV : MapsTo (inclusion J t s) χ.source U)
    (hy : ContMDiffOn I D₄ ∞ Y U)
    (hi : ∀ p ∈ U, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v))
    (hf : ContDiffOn ℝ ∞ f χ.target)
    (he : ∀ x ∈ χ.target, Y (χ.symm x).val = point (f x) x)
    {x : X} (hx : x ∈ χ.target) (hd : ‖fderiv ℝ f x‖ ≤ 1)
    (hB : ‖G (Y (χ.symm x).val)‖ ≤ 8) :
    (MetricCoordinates.fromAtlas hχ).density (EuclideanSpace.basisFun (Fin 3) ℝ)
      (inducedField S I (inclusion J t s) g) x ≤ 64 := by
  apply Propagation.density_upper (h.slab.slice_metric s) hχ hx
  intro v
  let w : TangentSpace I (χ.symm x).val :=
    mfderiv S I (inclusion J t s) (χ.symm x) (mfderiv S S χ.symm x v)
  change g (χ.symm x).val w w ≤ _
  rw [hi (χ.symm x).val (hV (χ.map_target hx))]
  have hh : mvfderiv I Y (χ.symm x).val w = point (fderiv ℝ f x v) v :=
    h.graph_velocity s hχ hU hV hy hf he hx v
  rw [hh]
  exact Propagation.graph_quadratic hB hd v

end Temporal.Space
end Curvature
