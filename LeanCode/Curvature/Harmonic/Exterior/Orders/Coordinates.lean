import Curvature.Harmonic.Exterior.Orders.Principal

/-!
# Identifying the exterior expressions with the geometric jets

The abstract slot correction is the chart formula for the covariant
derivative. This works at every rank. The sign and factor of two
on the Ricci side come from the harmonic coordinate equation.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)

local notation "I₀" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I₀ ∞ M]
    {g k : BilinearField I₀ M} {hg : IsRiemannian I₀ g} {r Λ : ℝ} (c : ExteriorChart hg r Λ)
    {x : X}

theorem V_step {U : Tensor.Field X M 0 2} (hU : Tensor.RegularOn basis ∞ U c.y.source)
    (n : ℕ) (A : Fin (2+n+1) → Index) (hx : x ∈ c.y.target) :
    c.V U (n+1) A x = part (A 0) (c.V U n (Fin.tail A)) x -
      ∑ j : Fin (2+n), ∑ b : Index,
        c.Γ b (A 0) (Fin.tail A j) x * c.V U n (Function.update (Fin.tail A) j b) x := by
  have hd (i : Index) (v : X) : basis.dualBasis i v = v i := by
    rw [Module.Basis.dualBasis_apply]
    exact RicciCoordinates.basis_repr v i
  rw [c.V_succ hU n A hx,Tensor.covarAt_apply]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,hd,
    show ∀ i, basis i = axis i from fun i => RicciCoordinates.basis_apply i]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_)
  rw [c.gamma_eq hx]
  rfl

theorem covariant_eq {U : Tensor.Field X M 0 2} (hU : Tensor.RegularOn basis ∞ U c.y.source)
    (J : Field) (u : Base) (d : ℝ)
    (he : ∀ i j x, x ∈ c.y.target → u i j c.G J x = d * c.V U 0 ![i,j] x)
    (n : ℕ) (A : Fin (2+n) → Index) (hx : x ∈ c.y.target) :
    covariant u n A c.G J x = d * c.V U n A x := by
  induction n generalizing x with
  | zero =>
    have h : ![A 0,A 1] = A := by funext i; fin_cases i <;> rfl
    exact (he _ _ x hx).trans (by rw [h])
  | succ n ih =>
    have heq : covariant u n (Fin.tail A) c.G J =ᶠ[𝓝 x] d • c.V U n (Fin.tail A) :=
      (c.y.open_target.eventually_mem hx).mono fun _ hz => ih _ hz
    rw [covariant,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,V_step c hU n A hx,
      step,part,heq.fderiv_eq (𝕜 := ℝ),fderiv_const_smul_field,Pi.smul_apply,smul_apply,
      smul_eq_mul,mul_sub,Finset.mul_sum]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih _ hx]
    exact mul_left_comm _ _ _

theorem leading_base (J : Field) (i j : Index) (hx : x ∈ c.y.target) :
    leading i j [] c.G J x =
      ∑ a, ∑ b, c.a x a b * RicciCoordinates.hess c.G x a b i j := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hd : DifferentiableAt ℝ (part b c.G) x :=
    (((c.smooth.fderiv_of_isOpen c.y.open_target (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := axis b))).contDiffAt (c.y.open_target.mem_nhds hx)).differentiableAt
        (by simp)
  exact congrArg (c.a x a b * ·) (RicciCoordinates.part_coord hd a i j)

theorem covariant_ricci (J : Field) (n : ℕ) (A : Fin (2+n) → Index) (hx : x ∈ c.y.target) :
    covariant ricciBase n A c.G J x = (-2:ℝ) * c.V (ricci hg) n A x := by
  have hr : Tensor.RegularOn basis ∞ (E := X) (ricci hg) c.y.source :=
    fun χ hχ i j => (ricci_regular hg basis χ hχ i j).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)
  refine covariant_eq c hr J ricciBase (-2) ?_ n A hx
  intro i j y hy
  rw [← c.R_eq hy]
  change leading i j [] c.G J y - 2 * c.Q y i j = _
  rw [leading_base c J i j hy,c.equation hy,add_sub_cancel_right]

theorem covariant_second (hk : Tensor.RegularOn basis ∞ (Tensor.ofFormField k) c.y.source)
    (n : ℕ) (A : Fin (2+n) → Index) (hx : x ∈ c.y.target) :
    covariant secondBase n A c.G (c.J k) x = c.V (Tensor.ofFormField k) n A x := by
  have h := covariant_eq c hk (c.J k) secondBase 1 (fun i j _ hy =>
    (c.J_eq k hy i j).trans (one_mul _).symm) n A hx
  rwa [one_mul] at h

theorem second_smooth (hk : Tensor.RegularOn basis ∞ (Tensor.ofFormField k) c.y.source) :
    ContDiffOn ℝ ∞ (c.J k) c.y.target := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have h (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => c.J k x i j) c.y.target :=
    (c.V_smooth hk 0 ![i,j]).congr fun _ hx => c.J_eq k hx i j
  exact L.contDiff.comp_contDiffOn (f := fun x i j => c.J k x i j)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (h i))

theorem chart_data (hk : Tensor.RegularOn basis ∞ (Tensor.ofFormField k) c.y.source) :
    Data c.y.target c.G (c.J k) :=
  ⟨c.y.open_target,c.smooth,second_smooth c hk,fun _ => c.positive⟩

end Curvature.Harmonic.ExteriorChart.Orders
