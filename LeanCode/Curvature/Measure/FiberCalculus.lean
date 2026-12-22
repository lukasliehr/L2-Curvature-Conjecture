import Curvature.Geometry.Optical.Smooth
import Curvature.Tensor.Derivative

/-!
# Fiber contraction and scalar Hessian rules

Lemma `st:xb-154:fiber-calculus`. The square sum of a contracted array is bounded row by row
with the Cauchy inequality. The Hessian of a composition G(f) is evaluated on two vectors by
fields through them, where the product and chain rules give `G'(f) D²f + G''(f) df ⊗ df`.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Measure.FiberCalculus

section Contraction

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The contraction `c_{ij} = ∑_ℓ a_{iℓ} b_{jℓ}`. -/
def contract (a : EuclideanSpace ℝ (I × K)) (b : EuclideanSpace ℝ (J × K)) :
    EuclideanSpace ℝ (I × J) := WithLp.toLp 2 fun ij => ∑ l, a (ij.1,l) * b (ij.2,l)

/-- `|c| ≤ |a||b|` for the Euclidean square-sum norms, also for empty index sets. -/
theorem contract_le (a : EuclideanSpace ℝ (I × K)) (b : EuclideanSpace ℝ (J × K)) :
    ‖contract a b‖ ≤ ‖a‖ * ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The same bound with explicit square roots. -/
theorem contraction (a : I → K → ℝ) (b : J → K → ℝ) :
    √(∑ i, ∑ j, (∑ l, a i l * b j l)^2) ≤ √(∑ i, ∑ l, a i l^2) * √(∑ j, ∑ l, b j l^2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _),
    Finset.sum_mul_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end Contraction

section Hessian
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : M}
    {g : BilinearField 𝓘(ℝ,E) M} [Fintype ι] [DecidableEq ι] {f : M → ℝ} {G : ℝ → ℝ}
    {O : Set ℝ} {U : Set M}

local notation "I₀" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `d(G(f)) = G'(f) df`. -/
theorem differential_comp (hf : MDifferentiableAt I₀ R f p) (hG : DifferentiableAt ℝ G (f p)) :
    mvfderiv I₀ (G ∘ f) p = deriv G (f p) • mvfderiv I₀ f p := by
  ext v
  change mfderiv I₀ R (G ∘ f) p v = _
  rw [mfderiv_comp_apply _ hG.mdifferentiableAt hf,mfderiv_eq_fderiv]
  change fderiv ℝ G (f p) (mvfderiv I₀ f p v) = _
  rw [fderiv_eq_smul_deriv,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

/-- Every tangent vector is the value of a local smooth field. -/
theorem exists_field (p : M) (v : TangentSpace I₀ p) :
    ∃ X : TangentField E M, SmoothOn X (chartAt E p).source ∧ X p = v := by
  have hc := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  let L := Atlas.differential hc (mem_chart_source E p)
  refine ⟨Atlas.constantField (chartAt E p) (L v),Atlas.constantField_smooth hc _,?_⟩
  exact (show (mfderiv I₀ I₀ (chartAt E p) p).IsInvertible from ⟨L,rfl⟩).inverse_apply_self v

/-- In its first lower slot a product of one-forms is evaluated on the first factor. -/
theorem insert_product {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (v : V)
    (A B : Tensor V 0 1) : Tensor.insert (r := 0) (s := 1) 0 v (product A B) =
      scalarEquiv V (Tensor.insert 0 v A) • B := by
  induction A using induction (finBasis ℝ V) with
  | zero => simp [product]
  | add a a' ha ha' =>
    rw [product,TensorProduct.add_tmul,map_add]
    erw [map_add (Tensor.insert (r := 0) (s := 1) 0 v)]
    rw [map_add,map_add,add_smul,← ha,← ha']
    rfl
  | smul t a ha =>
    rw [product,← TensorProduct.smul_tmul',map_smul]
    erw [map_smul (Tensor.insert (r := 0) (s := 1) 0 v)]
    rw [map_smul,map_smul,smul_assoc,← ha]
    rfl
  | elem u w =>
    induction B using induction (finBasis ℝ V) with
    | zero => simp [product]
    | add a a' ha ha' =>
      rw [product,TensorProduct.tmul_add,map_add]
      erw [map_add (Tensor.insert (r := 0) (s := 1) 0 v)]
      rw [smul_add,← ha,← ha']
      rfl
    | smul t a ha =>
      rw [product,TensorProduct.tmul_smul,map_smul]
      erw [map_smul (Tensor.insert (r := 0) (s := 1) 0 v)]
      rw [smul_comm,← ha]
      rfl
    | elem u' w' =>
      rw [product_elementary,insert_elementary,insert_elementary,map_smul,scalarEquiv_elementary,
        smul_eq_mul,mul_one]
      have h₁ : Fin.append w w' 0 = w 0 := Fin.append_left w w' 0
      have h₂ : Fin.append u u' = u' := funext fun j => Fin.elim0 j
      have h₃ : Fin.append w w' ∘ Fin.succAbove 0 = w' := funext fun j => by
        fin_cases j
        rfl
      rw [h₁]
      exact congrArg (w 0 v • ·) (congrArg₂ elementary h₂ h₃)

variable (b : Basis ι ℝ E) (hg : SmoothMetric 𝓘(ℝ,E) g)

/-- The value of the tensor `df`. -/
theorem df_apply (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn I₀ R ∞ f U)
    (v : TangentSpace I₀ p) : scalarEquiv _ (Tensor.insert 0 v
      (covariantDerivative b hg (Tensor.scalar E f) p)) = mvfderiv I₀ f p v := by
  obtain ⟨X,_,rfl⟩ := exists_field p v
  rw [covariantDerivative_insert]
  have h := covAlong_scalar hg b X hU hp hf
  rw [covAlong] at h
  rw [h,Tensor.scalar,LinearEquiv.apply_symm_apply]
  rfl

/-- The chain rule evaluated in the two derivative slots, for f on an open subset. -/
theorem hessian_comp_apply (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn I₀ R ∞ f U)
    (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) (hr : MapsTo f U O) (u v : TangentSpace I₀ p) :
    scalarEquiv _ (Tensor.insert 0 v (Tensor.insert 0 u (hessian b hg (G ∘ f) p))) =
      deriv G (f p) * scalarEquiv _ (Tensor.insert 0 v (Tensor.insert 0 u (hessian b hg f p))) +
        deriv (deriv G) (f p) * (mvfderiv I₀ f p u * mvfderiv I₀ f p v) := by
  obtain ⟨X,_,rfl⟩ := exists_field p u
  obtain ⟨Y,hY,rfl⟩ := exists_field p v
  let W := U ∩ (chartAt E p).source
  have hW : IsOpen W := hU.inter (chartAt E p).open_source
  have hm : p ∈ W := ⟨hp,mem_chart_source E p⟩
  have hfW := hf.mono (inter_subset_left : W ⊆ U)
  have hYW : SmoothOn Y W := hY.mono inter_subset_right
  have hc : ContMDiffOn I₀ R ∞ (G ∘ f) W := hG.contMDiffOn.comp hfW fun q hq => hr hq.1
  have hd (q : M) (hq : q ∈ W) : MDifferentiableAt I₀ R f q :=
    (hfW.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
  have hG' (x : ℝ) (hx : x ∈ O) : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hG'' : DifferentiableAt ℝ (deriv G) (f p) :=
    ((hG.deriv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
      (hO.mem_nhds (hr hp))).differentiableAt (by simp)
  have hYf : MDifferentiableAt I₀ R (Curvature.act Y f) p :=
    ((Optical.smooth_action hg hW hYW hfW).contMDiffAt (hW.mem_nhds hm)).mdifferentiableAt
      (by simp)
  rw [hessian_apply b hg hW hm hc X hYW,hessian_apply b hg hW hm hfW X hYW]
  have he : Curvature.act Y (G ∘ f) =ᶠ[𝓝 p] (deriv G ∘ f) * Curvature.act Y f := by
    filter_upwards [hW.mem_nhds hm] with q hq
    exact DFunLike.congr_fun (differential_comp (hd q hq) (hG' _ (hr hq.1))) (Y q)
  have h₁ : Curvature.act X (Curvature.act Y (G ∘ f)) p =
      deriv G (f p) * Curvature.act X (Curvature.act Y f) p +
        Curvature.act Y f p * (deriv (deriv G) (f p) * Curvature.act X f p) := by
    have h := DFunLike.congr_fun (he.mfderiv_eq (I := I₀) (I' := R)) (X p)
    refine h.trans ?_
    change mvfderiv I₀ ((deriv G ∘ f) * Curvature.act Y f) p (X p) = _
    rw [mvfderiv_mul (hG''.mdifferentiableAt.comp p (hd p hm)) hYf,
      differential_comp (hd p hm) hG'']
    rfl
  have h₂ : Curvature.act (hg.cov X Y) (G ∘ f) p =
      deriv G (f p) * Curvature.act (hg.cov X Y) f p :=
    DFunLike.congr_fun (differential_comp (hd p hm) (hG' _ (hr hp))) _
  rw [h₁,h₂]
  change _ = _ + deriv (deriv G) (f p) * (Curvature.act X f p * Curvature.act Y f p)
  ring

/-- `D²(G(f)) = G'(f) D²f + G''(f) df ⊗ df` on an open subset. -/
theorem hessian_comp_on (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn I₀ R ∞ f U)
    (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) (hr : MapsTo f U O) :
    hessian b hg (G ∘ f) p = deriv G (f p) • hessian b hg f p + deriv (deriv G) (f p) •
      product (covariantDerivative b hg (Tensor.scalar E f) p)
        (covariantDerivative b hg (Tensor.scalar E f) p) := by
  letI : FiniteDimensional ℝ (TangentSpace I₀ p) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ext_insert (finBasis ℝ (TangentSpace I₀ p)) fun u =>
    ext_insert (finBasis ℝ (TangentSpace I₀ p)) fun v => (scalarEquiv _).injective ?_
  let D := covariantDerivative b hg (Tensor.scalar E f) p
  have h : Tensor.insert (r := 0) (s := 1) 0 u (deriv G (f p) • hessian b hg f p +
      deriv (deriv G) (f p) • product D D) = deriv G (f p) • Tensor.insert 0 u (hessian b hg f p) +
        deriv (deriv G) (f p) • (mvfderiv I₀ f p u • D) := by
    rw [map_add,map_smul,map_smul,← df_apply b hg hU hp hf u]
    exact congrArg (fun A => _ + deriv (deriv G) (f p) • A) (insert_product u D D)
  rw [hessian_comp_apply b hg hU hp hf hO hG hr u v]
  refine Eq.trans ?_ (congrArg (fun A => scalarEquiv _ (Tensor.insert 0 v A)) h).symm
  simp only [map_add,map_smul,smul_eq_mul]
  rw [df_apply b hg hU hp hf v]

/-- The chain rule for the Hessian on the whole manifold, for a smooth function on an open
interval containing the values of f. -/
theorem hessian_comp (hf : ContMDiff I₀ R ∞ f) (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hr : range f ⊆ O) :
    hessian b hg (G ∘ f) = fun p => deriv G (f p) • hessian b hg f p + deriv (deriv G) (f p) •
      product (covariantDerivative b hg (Tensor.scalar E f) p)
        (covariantDerivative b hg (Tensor.scalar E f) p) :=
  funext fun p => hessian_comp_on b hg isOpen_univ (mem_univ p) hf.contMDiffOn hO hG
    fun q _ => hr (mem_range_self q)

end Hessian
end Curvature.Measure.FiberCalculus
