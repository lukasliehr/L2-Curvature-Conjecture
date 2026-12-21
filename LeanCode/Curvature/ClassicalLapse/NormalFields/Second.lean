import Curvature.ClassicalLapse.NormalData.Datum
import Curvature.ClassicalLapse.Family
import Curvature.Geometry.Optical.Trace

/-!
# Evolution of the second form on fixed label vectors

Convert the normal ADM equation on the coordinate basis to a
statement on arbitrary pairs of tangent vectors. The basis and
all expansion coefficients are held fixed in time.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open Module Atlas
open ClassicalLapse (hessian square)
open Sobolev (axis)

private theorem test_bilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin 3) ℝ V) (A : ℝ → LinearMap.BilinForm ℝ V) (B : LinearMap.BilinForm ℝ V)
    {U : Set ℝ} {s : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun r => A r (b i) (b j)) (B (b i) (b j)) U s)
    (v w : V) : HasDerivWithinAt (fun r => A r v w) (B v w) U s := by
  have he (K : LinearMap.BilinForm ℝ V) : K v w =
      ∑ i, ∑ j, b.repr v i * (b.repr w j * K (b i) (b j)) := by
    conv_lhs => rw [← b.sum_repr v,← b.sum_repr w]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he]
  exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    ((h i j).const_mul _).const_mul _

set_option maxHeartbeats 650000 in
private theorem labelSecond_basis (s : J) {χ : OpenPartialHomeomorph D.M X}
    (hχ : χ ∈ maximalAtlas S ∞ D.M) {x : D.M} (hx : x ∈ χ.source) (i j : Fin 3) :
    let b := coordinateBasis hχ hx Initial.basis
    let H := d.product.riemannian d.space s
    HasDerivWithinAt (fun r => d.product.second d.space r x (b i) (b j))
      (-hessian H (d.labelLapse s.val) x (b i) (b j) + d.labelLapse s.val x *
        (H.ricciValue x (b i) (b j) - 2 * square (d.product.metric s.val)
          (d.product.second d.space s.val) x (b i) (b j))) J.carrier s.val := by
  intro b H
  let z := (s.val,χ x)
  have hz : z ∈ J.carrier ×ˢ χ.target := ⟨s.property,χ.map_source hx⟩
  have hb (l : Fin 3) : differential hχ hx (b l) = axis l := by
    rw [show b l = (differential hχ hx).symm (Initial.basis l) from rfl,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [Initial.basis,axis]
  have hK (r : ℝ) : d.product.K d.space χ (r,χ x) i j =
      d.product.second d.space r x (b i) (b j) := by
    change coefficients χ (d.product.second d.space r) (χ x) (axis i) (axis j) = _
    rw [coefficients_apply hχ hx,← hb i,← hb j,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hQ : (d.product.K d.space χ z * (d.product.G χ z)⁻¹ * d.product.K d.space χ z) i j =
      square (d.product.metric s.val) (d.product.second d.space s.val) x (b i) (b j) := by
    rw [← d.product.square_matrix d.space hχ hz]
    dsimp only [z]
    rw [← hb i,← hb j,d.product.shape_coordinates d.space s hχ hx,
      coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hH : NormalEvolution.hessian (d.product.G χ) (d.product.n χ) z i j =
      hessian H (d.labelLapse s.val) x (b i) (b j) := by
    rw [d.product.hessian_spatial d.space hχ hz]
    dsimp only [z]
    rw [Tensor.inChart_apply Initial.basis hχ hx,Tensor.components_eq_evaluate]
    have h₀ : (coordinateBasis hχ hx Initial.basis) ∘ ![i,j] = ![b i,b j] :=
      by funext l; fin_cases l <;> rfl
    rw [h₀]
    rfl
  have hR : Chart.ricci (coefficients χ (d.product.metric s.val)) (χ x) (axis i) (axis j) =
      H.ricciValue x (b i) (b j) := by
    rw [← hb i,← hb j,(Hypersurface.traces_inChart H.toSmoothMetric hχ hx).1]
  have hn : d.product.n χ z = d.labelLapse s.val x := by
    simp only [Temporal.Parametrization.n,Temporal.inLabels,z,χ.left_inv hx]; rfl
  have ha := d.product.adm d.space hχ hz d.vacuum i j
  rw [hH,hQ,hn,d.mean_zero,zero_mul,add_zero] at ha
  dsimp only [z] at ha
  simp_rw [hK,hR] at ha
  exact ha

set_option maxHeartbeats 650000 in
theorem labelSecond (s : J) (x : D.M) (v w : TangentSpace S x) :
    let H := d.product.riemannian d.space s
    HasDerivWithinAt (fun r => d.product.second d.space r x v w)
      (-hessian H (d.labelLapse s.val) x v w + d.labelLapse s.val x *
        (H.ricciValue x v w - 2 * square (d.product.metric s.val)
          (d.product.second d.space s.val) x v w)) J.carrier s.val := by
  intro H
  letI := tangent_finite S x
  let B := Optical.bilinear (Tensor.hessian Initial.basis H.toSmoothMetric (d.labelLapse s.val) x)
  let L := chartD S x x
  let U := (Chart.ricci (H.representative x) (extChartAt S x x)).toBilinForm.comp
    L.toLinearMap L.toLinearMap
  let k := d.product.second d.space s.val x
  let Q := k.toBilinForm.comp LinearMap.id (((d.product.metric s.val x).inverse.comp k).toLinearMap)
  let A := -B + d.labelLapse s.val x • (U - (2:ℝ) • Q)
  have he (u y : TangentSpace S x) : A u y =
      -hessian H (d.labelLapse s.val) x u y + d.labelLapse s.val x *
        (H.ricciValue x u y - 2 * square (d.product.metric s.val)
          (d.product.second d.space s.val) x u y) := by
    simp only [A,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,B,Optical.bilinear_apply]
    rfl
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx := mem_chart_source X x
  rw [← he]
  exact test_bilinear (coordinateBasis hχ hx Initial.basis)
    (fun r => (d.product.second d.space r x).toBilinForm) A
    (fun i j => by rw [he]; exact d.labelSecond_basis s hχ hx i j) v w

end Curvature.Development
