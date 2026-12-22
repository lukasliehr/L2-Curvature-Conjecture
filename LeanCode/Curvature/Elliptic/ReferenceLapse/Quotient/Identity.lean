import Curvature.Measure.FiberCalculus

/-!
# First and second derivatives of a quotient

For `st:fd154-1:quotient`. Two smooth fields through given vectors turn the covariant Hessian of
a product into two scalar derivatives. The product rule for `w = n u` is then solved for the
gradient and the Hessian of `u = w/n`.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceLapse
open Tensor Measure.FiberCalculus

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : M}
    {g : BilinearField 𝓘(ℝ,E) M} [Fintype ι] [DecidableEq ι] {f h n w : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

variable (b : Basis ι ℝ E) (hg : SmoothMetric 𝓘(ℝ,E) g)

/-- The value of a two-tensor on an ordered pair of vectors, first slot first. -/
def value {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) : Tensor V 0 2 →ₗ[ℝ] ℝ :=
  (scalarEquiv V).toLinearMap ∘ₗ Tensor.insert (r := 0) (s := 0) 0 v ∘ₗ
    Tensor.insert (r := 0) (s := 1) 0 u

theorem value_ext {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {A B : Tensor V 0 2} (h : ∀ u v, value u v A = value u v B) : A = B :=
  ext_insert (finBasis ℝ V) fun u => ext_insert (finBasis ℝ V) fun v =>
    (scalarEquiv _).injective (h u v)

theorem value_product {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (u v : V) (A B : Tensor V 0 1) : value u v (product A B) =
      scalarEquiv V (Tensor.insert 0 u A) * scalarEquiv V (Tensor.insert 0 v B) := by
  change scalarEquiv V (Tensor.insert 0 v (Tensor.insert (r := 0) (s := 1) 0 u (product A B))) = _
  rw [insert_product,map_smul,map_smul,smul_eq_mul]

private theorem value_combination {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (u v : V) (A B : Tensor V 0 2) (S T : Tensor V 0 1) (r s t q : ℝ)
    {a a' c c' : ℝ} (h₁ : scalarEquiv V (Tensor.insert 0 u S) = a)
    (h₂ : scalarEquiv V (Tensor.insert 0 v S) = a')
    (h₃ : scalarEquiv V (Tensor.insert 0 u T) = c)
    (h₄ : scalarEquiv V (Tensor.insert 0 v T) = c') :
    value u v (r • A - s • (product S T + product T S) - t • B + q • product S S) =
      r * value u v A - s * (a * c' + c * a') - t * value u v B + q * (a * a') := by
  rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,map_add,
    value_product,value_product,value_product,h₁,h₂,h₃,h₄]
  rfl

private theorem quotient_algebra {N W K A B a a' c c' : ℝ} (hN : N ≠ 0)
    (h : A = N * K + W / N * B + (a * (N⁻¹ * c' - N⁻¹ ^ 2 * W * a') +
      (N⁻¹ * c - N⁻¹ ^ 2 * W * a) * a')) :
    K = N⁻¹ * A - N⁻¹ ^ 2 * (a * c' + c * a') - N⁻¹ ^ 2 * W * B + 2 * N⁻¹ ^ 3 * W * (a * a') := by
  rw [h]
  field_simp
  ring

/-- The product rule for the Hessian, evaluated on two vectors. -/
theorem hessian_mul_apply (hf : ContMDiff I₀ R ∞ f) (hh : ContMDiff I₀ R ∞ h)
    (u v : TangentSpace I₀ p) :
    value u v (hessian b hg (f * h) p) =
      f p * value u v (hessian b hg h p) + h p * value u v (hessian b hg f p) +
        (mvfderiv I₀ f p u * mvfderiv I₀ h p v + mvfderiv I₀ h p u * mvfderiv I₀ f p v) := by
  obtain ⟨X,_,rfl⟩ := exists_field p u
  obtain ⟨Y,hY,rfl⟩ := exists_field p v
  let W := (chartAt E p).source
  have hW : IsOpen W := (chartAt E p).open_source
  have hm : p ∈ W := mem_chart_source E p
  have hd {k : M → ℝ} (hk : ContMDiff I₀ R ∞ k) (q : M) : MDifferentiableAt I₀ R k q :=
    hk.mdifferentiable (by simp) q
  have hY' {k : M → ℝ} (hk : ContMDiff I₀ R ∞ k) : MDifferentiableAt I₀ R (Curvature.act Y k) p :=
    ((Optical.smooth_action hg hW hY hk.contMDiffOn).contMDiffAt (hW.mem_nhds hm)).mdifferentiableAt
      (by simp)
  have he : Curvature.act Y (f * h) = f * Curvature.act Y h + h * Curvature.act Y f := by
    funext q
    change mvfderiv I₀ (f * h) q (Y q) = _
    rw [mvfderiv_mul (hd hf q) (hd hh q)]
    rfl
  have h₁ : Curvature.act X (Curvature.act Y (f * h)) p =
      f p * Curvature.act X (Curvature.act Y h) p + Curvature.act Y h p * Curvature.act X f p +
        (h p * Curvature.act X (Curvature.act Y f) p +
          Curvature.act Y f p * Curvature.act X h p) := by
    rw [he]
    change mvfderiv I₀ (f * Curvature.act Y h + h * Curvature.act Y f) p (X p) = _
    rw [mvfderiv_add ((hd hf p).mul (hY' hh)) ((hd hh p).mul (hY' hf)),
      mvfderiv_mul (hd hf p) (hY' hh),mvfderiv_mul (hd hh p) (hY' hf)]
    rfl
  have h₂ : Curvature.act (hg.cov X Y) (f * h) p =
      f p * Curvature.act (hg.cov X Y) h p + h p * Curvature.act (hg.cov X Y) f p := by
    change mvfderiv I₀ (f * h) p (hg.cov X Y p) = _
    rw [mvfderiv_mul (hd hf p) (hd hh p)]
    rfl
  have e₁ := hessian_apply b hg hW hm (hf.mul hh).contMDiffOn X hY
  have e₂ := hessian_apply b hg hW hm hf.contMDiffOn X hY
  have e₃ := hessian_apply b hg hW hm hh.contMDiffOn X hY
  refine e₁.trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y => f p * x + h p * y +
    (Curvature.act X f p * Curvature.act Y h p + Curvature.act X h p * Curvature.act Y f p))
      e₃ e₂).symm
  rw [h₁,h₂]
  ring

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem quotient_smooth (hn : ContMDiff I₀ R ∞ n) (hw : ContMDiff I₀ R ∞ w) (h₀ : ∀ x, n x ≠ 0) :
    ContMDiff I₀ R ∞ (w / n) := hw.div₀ hn h₀

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `du = n⁻¹ dw - n⁻² w dn`. -/
theorem quotient_differential (hn : ContMDiff I₀ R ∞ n) (hw : ContMDiff I₀ R ∞ w)
    (h₀ : ∀ x, n x ≠ 0) (v : TangentSpace I₀ p) : mvfderiv I₀ (w / n) p v =
      (n p)⁻¹ * mvfderiv I₀ w p v - (n p)⁻¹ ^ 2 * w p * mvfderiv I₀ n p v := by
  have hu := quotient_smooth hn hw h₀
  have he : n * (w / n) = w := funext fun x => mul_div_cancel₀ _ (h₀ x)
  have h : mvfderiv I₀ (n * (w / n)) p v =
      n p * mvfderiv I₀ (w / n) p v + (w / n) p * mvfderiv I₀ n p v := by
    rw [mvfderiv_mul (hn.mdifferentiable (by simp) p) (hu.mdifferentiable (by simp) p)]
    rfl
  rw [he,Pi.div_apply] at h
  have := h₀ p
  rw [h]
  field_simp
  ring

/-- The gradient of the quotient as a tensor. -/
theorem quotient_gradient (hn : ContMDiff I₀ R ∞ n) (hw : ContMDiff I₀ R ∞ w)
    (h₀ : ∀ x, n x ≠ 0) : covariantDerivative b hg (Tensor.scalar E (w / n)) p =
      (n p)⁻¹ • covariantDerivative b hg (Tensor.scalar E w) p -
        ((n p)⁻¹ ^ 2 * w p) • covariantDerivative b hg (Tensor.scalar E n) p := by
  letI : FiniteDimensional ℝ (TangentSpace I₀ p) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ext_insert (finBasis ℝ (TangentSpace I₀ p)) fun v => (scalarEquiv _).injective ?_
  rw [df_apply b hg isOpen_univ (mem_univ p) (quotient_smooth hn hw h₀).contMDiffOn,
    quotient_differential hn hw h₀,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,
    df_apply b hg isOpen_univ (mem_univ p) hw.contMDiffOn,
    df_apply b hg isOpen_univ (mem_univ p) hn.contMDiffOn]
  rfl

/-- `∇²u = n⁻¹ ∇²w - n⁻² (dn ⊗ dw + dw ⊗ dn) - n⁻² w ∇²n + 2 n⁻³ w dn ⊗ dn`. -/
theorem quotient_hessian (hn : ContMDiff I₀ R ∞ n) (hw : ContMDiff I₀ R ∞ w)
    (h₀ : ∀ x, n x ≠ 0) :
    let dn := covariantDerivative b hg (Tensor.scalar E n) p
    let dw := covariantDerivative b hg (Tensor.scalar E w) p
    hessian b hg (w / n) p = (n p)⁻¹ • hessian b hg w p -
      (n p)⁻¹ ^ 2 • (product dn dw + product dw dn) - ((n p)⁻¹ ^ 2 * w p) • hessian b hg n p +
        (2 * (n p)⁻¹ ^ 3 * w p) • product dn dn := by
  intro dn dw
  letI : FiniteDimensional ℝ (TangentSpace I₀ p) := inferInstanceAs (FiniteDimensional ℝ E)
  refine value_ext fun u v => ?_
  have hu := quotient_smooth hn hw h₀
  have hd {k : M → ℝ} (hk : ContMDiff I₀ R ∞ k) (v : TangentSpace I₀ p) :=
    df_apply b hg isOpen_univ (mem_univ p) hk.contMDiffOn v
  have he : n * (w / n) = w := funext fun x => mul_div_cancel₀ _ (h₀ x)
  have h := hessian_mul_apply b hg hn hu u v
  rw [he,quotient_differential hn hw h₀,quotient_differential hn hw h₀,Pi.div_apply] at h
  exact (quotient_algebra (h₀ p) h).trans (value_combination u v _ _ dn dw _ _ _ _
    (hd hn u) (hd hn v) (hd hw u) (hd hw v)).symm

end Curvature.Elliptic.ReferenceLapse
