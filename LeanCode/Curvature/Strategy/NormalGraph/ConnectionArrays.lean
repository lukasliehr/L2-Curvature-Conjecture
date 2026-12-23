import Curvature.Atoms.ArraySlot
import Curvature.Geometry.CurvatureVariation
import Curvature.Harmonic.Exterior.Basic
import Curvature.Measure.MetricWeights

/-!
# Cartesian arrays of the metric gradient and the connection

For `st:fd039-1:metric-from-connection` and `st:fd039-1:connection-speed`.
A metric path is a jointly smooth family of Riemannian metrics on
`[0,S] × ℝ³` with a uniform comparison. Lowering or raising the output slot
costs one factor `Q` in the Euclidean square sum of the array.
-/

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Matrix Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)
open MetricWeights (Comparable matrix)
open Geometry.CurvatureVariation Atoms
open Harmonic.ExteriorChart (basis)

local notation "S₃" => 𝓘(ℝ,X)

/-- The Cartesian coefficients of a path of forms on space-time. -/
def coeff (g : ℝ → BilinearField S₃ X) (z : ℝ × X) : Chart.Form X := g z.1 z.2

/-- A jointly smooth path of Riemannian metrics on `[0,S] × ℝ³` between `Q⁻¹` and `Q`. -/
structure MetricPath (S Q : ℝ) (g : ℝ → BilinearField S₃ X) : Prop where
  smooth : ContDiffOn ℝ ∞ (coeff g) (Icc 0 S ×ˢ univ)
  metric : ∀ t ∈ Icc 0 S, IsRiemannian S₃ (g t)
  comparable : ∀ t ∈ Icc 0 S, Comparable (g t) Q

/-- Arrays with three slots, the last one separated from the other two. -/
abbrev Array₃ := EuclideanSpace ℝ ((Fin 3 × Fin 3) × Fin 3)

/-- The array `d(e_l)(e_i,e_j)` of a trilinear form. -/
def formArray : Chart.Lin (Chart.Lin X (Chart.Form X)) Array₃ := LinearMap.toContinuousLinearMap {
  toFun := fun d : Chart.Lin X (Chart.Form X) =>
    WithLp.toLp 2 fun q => d (basis q.1.1) (basis q.1.2) (basis q.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

/-- The array `Γ^a_{ij}` with the output index in the last place. -/
def connArray : Chart.Lin (Chart.Lin X (Chart.Lin X X)) Array₃ := LinearMap.toContinuousLinearMap {
  toFun := fun Γ : Chart.Lin X (Chart.Lin X X) =>
    WithLp.toLp 2 fun q => Γ (basis q.1.1) (basis q.1.2) q.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

/-- The spatial differential of the coefficients. -/
def metricGradient (g : BilinearField S₃ X) (x : X) : Chart.Lin X (Chart.Form X) :=
  fderiv ℝ (fun y => (g y : Chart.Form X)) x

/-- The Christoffel symbols in Cartesian coordinates. -/
def gamma (g : BilinearField S₃ X) (x : X) : Chart.Lin X (Chart.Lin X X) :=
  Chart.christoffel (fun y => (g y : Chart.Form X)) x

/-- The time derivative of the Christoffel symbols within `[0,S]`. -/
def gammaRate (S : ℝ) (g : ℝ → BilinearField S₃ X) (t : ℝ) (x : X) :
    Chart.Lin X (Chart.Lin X X) :=
  derivWithin (fun s => gamma (g s) x) (Icc 0 S) t

section Pointwise

variable {g : BilinearField S₃ X} (hg : IsRiemannian S₃ g) {Q : ℝ} (hQ : 1 ≤ Q)
    (h : Comparable g Q) (x : X)

theorem array_swap (z w : Array₃) (he : ∀ l i j, w ((l,i),j) = z ((l,j),i)) : ‖w‖ = ‖z‖ :=
  ArraySlot.reindex (⟨fun q => ((q.1.1,q.2),q.1.2),fun q => ((q.1.1,q.2),q.1.2),
    fun _ => rfl,fun _ => rfl⟩ : (Fin 3 × Fin 3) × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3) z w
      fun _ => he _ _ _

theorem array_turn (z w : Array₃) (he : ∀ l i j, w ((l,i),j) = z ((i,l),j)) : ‖w‖ = ‖z‖ :=
  ArraySlot.reindex (⟨fun q => ((q.1.2,q.1.1),q.2),fun q => ((q.1.2,q.1.1),q.2),
    fun _ => rfl,fun _ => rfl⟩ : (Fin 3 × Fin 3) × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3) z w
      fun _ => he _ _ _

theorem array_cycle (z w : Array₃) (he : ∀ l i j, w ((l,i),j) = z ((j,l),i)) : ‖w‖ = ‖z‖ :=
  ArraySlot.reindex (⟨fun q => ((q.1.2,q.2),q.1.1),fun q => ((q.2,q.1.1),q.1.2),
    fun _ => rfl,fun _ => rfl⟩ : (Fin 3 × Fin 3) × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3) z w
      fun _ => he _ _ _

theorem gram_operator (G : Chart.Form X) (hs : ∀ u v, G u v = G v u) (v : X) (j : Fin 3) :
    euclideanOperator (n := 3) (Chart.gram (E := X) G basis) v j = G v (basis j) := by
  rw [euclideanOperator_apply,hs v]
  have he := congrArg (G (basis j)) (basis.sum_repr v)
  rw [← he,map_sum]
  change ∑ a, Chart.gram (E := X) G basis j a * v a = _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,Chart.gram_apply,smul_eq_mul,mul_comm]
  rfl

include hg hQ h

/-- The gradient of the metric is controlled by the connection. -/
theorem gradient_le : ‖formArray (metricGradient g x)‖ ≤ 2 * Q * ‖connArray (gamma g x)‖ := by
  have hm := MetricWeights.metric_on hg
  let J := euclideanOperator (matrix g x)
  let z : Array₃ := ArraySlot.apply J (connArray (gamma g x))
  have hz (l i j : Fin 3) : z ((l,i),j) = g x (gamma g x (basis l) (basis i)) (basis j) :=
    gram_operator (g x) (hm.symm x (mem_univ x)) _ j
  let w : Array₃ := WithLp.toLp 2 fun q => z ((q.1.1,q.2),q.1.2)
  have hw : ‖w‖ = ‖z‖ := array_swap z w fun _ _ _ => rfl
  have hb : ‖z‖ ≤ Q * ‖connArray (gamma g x)‖ := (ArraySlot.array_slot J _).trans
    (mul_le_mul_of_nonneg_right (MetricWeights.matrix_bounds hg hQ h x).2.2.1 (norm_nonneg _))
  have he : formArray (metricGradient g x) = z + w := by
    ext ⟨⟨l,i⟩,j⟩
    change metricGradient g x (basis l) (basis i) (basis j) = z ((l,i),j) + z ((l,j),i)
    rw [hz,hz]
    refine (hm.compatible (mem_univ x) _ _ _).trans (congrArg₂ (· + ·) rfl ?_)
    exact hm.symm x (mem_univ x) _ _
  rw [he]
  refine (norm_add_le z w).trans ?_
  rw [hw]
  linarith only [hb]

/-- The connection is controlled by the gradient of the metric. -/
theorem gamma_le : ‖connArray (gamma g x)‖ ≤ 3/2 * Q * ‖formArray (metricGradient g x)‖ := by
  have hm := MetricWeights.metric_on hg
  let J := euclideanOperator (matrix g x)⁻¹
  let d := formArray (metricGradient g x)
  let u : Array₃ := WithLp.toLp 2 fun q => d ((q.1.2,q.1.1),q.2)
  let w : Array₃ := WithLp.toLp 2 fun q => d ((q.2,q.1.1),q.1.2)
  let z : Array₃ := (1/2 : ℝ) • (d + u - w)
  have hu : ‖u‖ = ‖d‖ := array_turn d u fun _ _ _ => rfl
  have hw : ‖w‖ = ‖d‖ := array_cycle d w fun _ _ _ => rfl
  have hz : ‖z‖ ≤ 3/2 * ‖d‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_sub_le (d+u) w,norm_add_le d u,hu,hw]
  have he : connArray (gamma g x) = ArraySlot.apply J z := by
    ext ⟨⟨i,j⟩,a⟩
    change basis.repr (gamma g x (basis i) (basis j)) a = _
    rw [hm.coord_inverse_gram (mem_univ x) basis]
    refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
    exact hm.christoffel_lower (mem_univ x) _ _ _
  rw [he]
  refine (ArraySlot.array_slot J z).trans ((mul_le_mul
    (MetricWeights.matrix_bounds hg hQ h x).2.2.2 hz (norm_nonneg _)
      (zero_le_one.trans hQ)).trans_eq ?_)
  ring

end Pointwise

namespace MetricPath

variable {S Q : ℝ} {g : ℝ → BilinearField S₃ X} (hg : MetricPath S Q g)
include hg

theorem metrics : Metrics (Icc 0 S) univ (coeff g) :=
  ⟨hg.smooth,fun t ht => MetricWeights.metric_on (hg.metric t ht)⟩

variable (hS : 0 < S)
include hS

/-- The Christoffel symbols and their time derivative are jointly smooth. -/
theorem gamma_smooth :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => gamma (g z.1) z.2) (Icc 0 S ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => gammaRate S g z.1 z.2) (Icc 0 S ×ˢ univ) := by
  have h := hg.metrics.symbols_smooth (.closed hS)
  exact ⟨h,rate_smooth (.closed hS) isOpen_univ h⟩

theorem gamma_deriv {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) :
    HasDerivWithinAt (fun s => gamma (g s) x) (gammaRate S g t x) (Icc 0 S) t :=
  hasRate' (.closed hS) (hg.metrics.symbols_smooth (.closed hS)) (z := (t,x)) ⟨ht,mem_univ x⟩

theorem gradient_smooth :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => metricGradient (g z.1) z.2) (Icc 0 S ×ˢ univ) :=
  space_smooth (.closed hS) isOpen_univ hg.smooth

end MetricPath
end Curvature.Strategy.NormalGraph
