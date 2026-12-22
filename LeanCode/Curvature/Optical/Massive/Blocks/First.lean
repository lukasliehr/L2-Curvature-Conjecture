import Curvature.Optical.Hodge.Operators.Formula

/-!
# The scalar-pair and covector block

Definition `st:fd110-1:blocks`. The two scalar entries carry trivial
connection. In a positive orthonormal frame curl is the first derivative
of the second component minus the second derivative of the first.
The alternating contraction in the formal adjoint has the indicated
opposite signs in its two rows.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

abbrev ScalarPair := EuclideanSpace ℂ (Fin 2)
abbrev W₁ := WithLp 2 (ScalarPair × Covector)

def rotation₁ : W₁ →L[ℂ] W₁ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (0,turnCovector u.ofLp.2)
    map_add' u v := by
      simp only [WithLp.ofLp_add,Prod.snd_add,map_add,← WithLp.toLp_add,Prod.mk_add_mk,zero_add]
    map_smul' c u := by
      simp only [WithLp.ofLp_smul,Prod.smul_snd,map_smul,RingHom.id_apply,
        ← WithLp.toLp_smul,Prod.smul_mk,smul_zero] }

theorem rotation₁_apply (u : W₁) :
    rotation₁ u = WithLp.toLp 2 (0,turnCovector u.ofLp.2) := rfl

def divCurl : Gradient 2 W₁ →L[ℂ] ScalarPair :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 ![(g 0).ofLp.2 0 + (g 1).ofLp.2 1,
      (g 0).ofLp.2 1 - (g 1).ofLp.2 0]
    map_add' g h := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [WithLp.ofLp_add] <;> abel
    map_smul' c g := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [WithLp.ofLp_smul,mul_add,mul_sub] }

theorem divCurl_apply (g : Gradient 2 W₁) :
    divCurl g = WithLp.toLp 2 ![(g 0).ofLp.2 0 + (g 1).ofLp.2 1,
      (g 0).ofLp.2 1 - (g 1).ofLp.2 0] := rfl

def divCurlStar : Gradient 2 W₁ →L[ℂ] Covector :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 ![-(g 0).ofLp.1 0 + (g 1).ofLp.1 1,
      -(g 1).ofLp.1 0 - (g 0).ofLp.1 1]
    map_add' g h := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [WithLp.ofLp_add] <;> abel
    map_smul' c g := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [WithLp.ofLp_smul,mul_add,mul_sub] }

theorem divCurlStar_apply (g : Gradient 2 W₁) :
    divCurlStar g = WithLp.toLp 2 ![-(g 0).ofLp.1 0 + (g 1).ofLp.1 1,
      -(g 1).ofLp.1 0 - (g 0).ofLp.1 1] := rfl

def contract₁ : Gradient 2 W₁ →L[ℂ] W₁ :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 (divCurl g, divCurlStar g)
    map_add' g h := by
      simp only [map_add,← WithLp.toLp_add]
      rfl
    map_smul' c g := by
      simp only [map_smul,RingHom.id_apply,← WithLp.toLp_smul]
      rfl }

def block₁ : Block W₁ := ⟨rotation₁,contract₁⟩

theorem pair₁ (u v : W₁) :
    ⟪v,u⟫_ℂ = (∑ i, u.ofLp.1 i * conj (v.ofLp.1 i)) +
      ∑ i, u.ofLp.2 i * conj (v.ofLp.2 i) := by
  simp only [WithLp.prod_inner_apply,PiLp.inner_apply,RCLike.inner_apply]

variable (L : Coordinates)

def D₁ (w : X → Covector) (x : X) : ScalarPair :=
  WithLp.toLp 2 ![∑ i, covectorGrad L w x i i,covectorGrad L w x 0 1 - covectorGrad L w x 1 0]

def D₁Star (p : X → ScalarPair) (x : X) : Covector :=
  WithLp.toLp 2 ![-fderiv ℝ p x (L.e x 0) 0 + fderiv ℝ p x (L.e x 1) 1,
    -fderiv ℝ p x (L.e x 1) 0 - fderiv ℝ p x (L.e x 0) 1]

variable {u : X → W₁} {x : X}

theorem grad₁_scalar (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    (block₁.grad L u x i).ofLp.1 = fderiv ℝ (fun y => (u y).ofLp.1) x (L.e x i) := by
  let T : W₁ →L[ℝ] ScalarPair := (WithLp.fstL 2 ℂ _ _).restrictScalars ℝ
  change T (block₁.grad L u x i) = fderiv ℝ (T ∘ u) x (L.e x i)
  rw [Block.grad_apply,map_add,map_smul,fderiv_comp _ T.differentiableAt hu,
    T.fderiv,ContinuousLinearMap.comp_apply]
  change _ + spin L x i • (0 : ScalarPair) = _
  rw [smul_zero,add_zero]

theorem grad₁_covector (hu : DifferentiableAt ℝ u x) (i j : Fin 2) :
    (block₁.grad L u x i).ofLp.2 j = covectorGrad L (fun y => (u y).ofLp.2) x i j := by
  let T : W₁ →L[ℝ] Covector := (WithLp.sndL 2 ℂ _ _).restrictScalars ℝ
  change T (block₁.grad L u x i) j = fderiv ℝ (T ∘ u) x (L.e x i) j -
    ∑ a, L.omega x (L.e x i) a j • (u x).ofLp.2 a
  rw [Block.grad_apply,map_add,map_smul,fderiv_comp _ T.differentiableAt hu,
    T.fderiv,ContinuousLinearMap.comp_apply,PiLp.add_apply,PiLp.smul_apply]
  change _ + spin L x i • turnCovector (u x).ofLp.2 j = _
  rw [turnCovector_apply,smul_neg,Finset.smul_sum,sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by rw [omega_eq L,mul_smul,spin]

theorem block₁_expr (hu : DifferentiableAt ℝ u x) :
    block₁.expr L u x = WithLp.toLp 2
      (D₁ L (fun y => (u y).ofLp.2) x,D₁Star L (fun y => (u y).ofLp.1) x) := by
  change WithLp.toLp 2 (divCurl (block₁.grad L u x),divCurlStar (block₁.grad L u x)) = _
  simp only [divCurl_apply,divCurlStar_apply,D₁,D₁Star,Fin.sum_univ_two,
    grad₁_scalar L hu,grad₁_covector L hu]

end Curvature.Optical.Massive
