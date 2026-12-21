import Curvature.Heat.Setting.Cotangent.Graph

/-!
# Negative trace of the closed covector gradient

The first slot of the decoded tensor is the derivative slot.
Taking the diagonal in an orthonormal coframe gives contraction
by the inverse metric in coordinates. This works for arbitrary
classes in the form domain, also before taking a test limit.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane
variable {c : ℝ} (P : Comparable c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem trace_read (x : X) (T : Fin 2 → Fin 2 → E) :
    (∑ a, transform (P.read x) (fun i => transform (P.read x) (T i) a) a) =
      ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) • T i j := by
  rw [← P.read_gram]
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Matrix.transpose_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.smul_sum,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def diagonal (μ : Measure X) : Rows (Lp (Rows E) 2 μ) →L[ℂ] Lp E 2 μ :=
  ∑ i : Fin 2, ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => E) i).compLpL 2 μ).comp
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => Lp (Rows E) 2 μ) i)

theorem diagonal_ae {μ : Measure X} (T : Rows (Lp (Rows E) 2 μ)) :
    ⇑(diagonal μ T) =ᵐ[μ] fun x => ∑ i, T i x i := by
  let L := fun i => PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => E) i
  rw [diagonal,sum_apply]
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => (L i).compLpL 2 μ (T i))).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => (L i).coeFn_compLpL (T i)] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

end Plane

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


def tensorRep (T : B.H₂ P) (x : X) (i : Fin 2) : Fin 2 → B.Fibre x :=
  transform (P.coframe x) fun a => (B.formCoords P).representative (T a) x i

theorem tensorRep_read (T : B.H₂ P) (x : X) (i a : Fin 2) :
    transform (P.read x) (B.tensorRep P T x i) a =
      (B.formCoords P).representative (T a) x i := by
  rw [tensorRep,transform_mul,P.read_coframe,transform_one]

theorem tensorRep_test (z : B.formTests) :
    ∀ᵐ x ∂P.μ, B.tensorRep P ((B.formGraph P).grad z) x = B.induced P z.val x := by
  let T := (B.formGraph P).grad z
  have he (a : Fin 2) : ∀ᵐ x ∂P.μ, (B.formCoords P).representative (T a) x =
      (B.readDerivative P a z).val x := by
    apply (B.formCoords P).ae_iff.mp
    rw [Coordinates.encode_representative]
    exact B.formGraph_grad_ae P z a
  filter_upwards [ae_all_iff.mpr he] with x hx
  funext i
  apply (P.orthogonal x (B.Fibre x)).injective
  apply PiLp.ext
  intro a
  exact (B.tensorRep_read P T x i a).trans ((congrFun (hx a) i).trans
    (B.readDerivative_apply P a z x i))

theorem diagonal_point (T : B.H₂ P) (x : X) :
    (∑ a, T a x a) =
      B.iso x (∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) • B.tensorRep P T x i j) := by
  rw [← trace_read]
  simp only [B.tensorRep_read,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg (fun f : X → Rows B.ModelC => f x a)
    ((B.formCoords P).encode_representative (T a)).symm
  refine h.trans ((B.form_encode P _ x a).trans ?_)
  rfl

def negativeTrace : B.H₂ P →L[ℂ] B.H P :=
  -(diagonal P.μ (E := B.ModelC))

def starGradient : (B.formGraph P).Domain →L[ℂ] B.H P :=
  (B.negativeTrace P).comp (B.formGraph P).gradient

theorem negativeTrace_ae (T : B.H₂ P) :
    ∀ᵐ x ∂P.μ, B.coords.representative (B.negativeTrace P T) x =
      -∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) • B.tensorRep P T x i j := by
  filter_upwards [diagonal_ae T,Lp.coeFn_neg (diagonal P.μ T)] with x hx hn
  apply (B.iso x).injective
  have he := congrFun (B.coords.encode_representative (B.negativeTrace P T)) x
  refine he.trans ?_
  change (-(diagonal P.μ T)) x = _
  rw [hn,Pi.neg_apply,hx,B.diagonal_point,map_neg]

theorem starGradient_ae (u : (B.formGraph P).Domain) :
    ∀ᵐ x ∂P.μ, B.coords.representative (B.starGradient P u) x =
      -∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) •
        B.tensorRep P ((B.formGraph P).gradient u) x i j :=
  B.negativeTrace_ae P _

theorem starGradient_test (z : B.formTests) :
    B.starGradient P ((B.formGraph P).lift z) = B.testClass P (B.adjoint P z) := by
  apply Lp.ext
  filter_upwards [B.starGradient_ae P ((B.formGraph P).lift z),B.tensorRep_test P z,
    B.testClassLp_ae P 2 (B.adjoint P z)] with x hx ht he
  rw [TestGraph.gradient_lift,ht] at hx
  have hm := congrFun (B.coords.encode_representative
    (B.starGradient P ((B.formGraph P).lift z))) x
  exact hm.symm.trans ((congrArg (B.iso x) hx).trans he.symm)

theorem closed_parts (u : (B.testGraph P).Domain) (w : (B.formGraph P).Domain) :
    ⟪(B.formGraph P).iota w,(B.testGraph P).gradient u⟫_ℂ =
      ⟪B.starGradient P w,(B.testGraph P).iota u⟫_ℂ := by
  have he : (fun v => ⟪(B.formGraph P).iota v,(B.testGraph P).gradient u⟫_ℂ) =
      (fun v => ⟪B.starGradient P v,(B.testGraph P).iota u⟫_ℂ) := by
    refine (B.formGraph P).test_dense.equalizer (by fun_prop) (by fun_prop) ?_
    funext z
    simp only [Function.comp_apply,B.starGradient_test]
    exact B.weak_gradient P u z
  exact congrFun he w

end Plane.BundleData
end Curvature.Heat
