import Curvature.Optical.PlaneEnergy.Hodge.Identity

/-!
# The localized pointwise estimate on a surface

For `st:fd109-2:face-hodge`. The divergence is the metric trace of the
derivative slot with the first tensor slot. The exterior derivative keeps
both ordered slots. Multiply the field by a smooth cutoff before forming
the current and move its derivative to the right by the Leibniz rule.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PlaneHodge

open Tensor Tensor.WeightedContractions
open DivCurl.Recovery.Current (vector vectorTensor combine_add)

section Algebra

variable {κ V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- The alternating part of the first two slots, in both orders. -/
def alternate (Z : Tensor V 0 (n+2)) : Tensor V 0 (n+2) := Z - permute (Equiv.swap 0 1) Z

variable [Fintype κ] [DecidableEq κ] (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (e : Basis κ ℝ V) (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

theorem alternate_jet (Z : Tensor V 0 (n+2)) (i j : κ) (I : Fin n → κ) :
    jet e (alternate Z) i j I = jet e Z i j I - jet e Z j i I := by
  rw [jet,alternate,map_sub,Pi.sub_apply,permute_components]
  refine congrArg (_ - ·) (congrArg (fun J => components e 0 _ Z (Fin.elim0,J)) ?_)
  funext a
  rw [Function.comp_apply,Equiv.symm_swap]
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · rw [Equiv.swap_apply_left]
    rfl
  · rw [show Fin.succ 0 = (1 : Fin (n+2)) from rfl,Equiv.swap_apply_right]
    rfl
  · have h₁ : a.succ.succ ≠ (1 : Fin (n+2)) :=
      fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h₁]
    rfl

include he

theorem alternate_sq (Z : Tensor V 0 (n+2)) :
    metricNorm L (alternate Z) ^ 2 =
      ∑ i, ∑ j, ∑ I, (jet e Z i j I - jet e Z j i I) ^ 2 := by
  rw [jet_sq L e he]
  simp only [alternate_jet]

include hs

omit [FiniteDimensional ℝ V] in
theorem trace_component (Z : Tensor V 0 (n+2)) (I : Fin n → κ) :
    components e 0 n (tracePair L Z) (Fin.elim0,I) = ∑ i, jet e Z i i I := by
  have hG : Matrix.of (fun i j => L (e i) (e j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,he,Matrix.one_apply]
  rw [tracePair_components L e hs,hG,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

omit [FiniteDimensional ℝ V] in
theorem trace_sq (Z : Tensor V 0 (n+2)) :
    metricNorm L (tracePair L Z) ^ 2 = ∑ I, (∑ i, jet e Z i i I) ^ 2 := by
  rw [norm_sq L e he]
  simp only [trace_component L hs e he]

end Algebra

section Sums

variable {κ A : Type*} [Fintype κ] [Fintype A] (a : κ → ℝ) (f : κ → A → ℝ)
    (z : κ → κ → A → ℝ) {q : ℝ}

private theorem mass : (∑ i, ∑ j, ∑ I, a i ^ 2 * f j I ^ 2) =
    (∑ i, a i ^ 2) * ∑ i, ∑ I, f i I ^ 2 := by
  simp only [← Finset.mul_sum,Finset.sum_mul]

private theorem mass' : (∑ i, ∑ j, ∑ I, a j ^ 2 * f i I ^ 2) =
    (∑ i, a i ^ 2) * ∑ i, ∑ I, f i I ^ 2 := by
  rw [Finset.sum_comm,mass]

theorem skew_cut (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    (1/2) * (∑ i, ∑ j, ∑ I, (a i * f j I + q * z i j I - (a j * f i I + q * z j i I)) ^ 2) ≤
      (∑ i, ∑ j, ∑ I, (z i j I - z j i I) ^ 2) +
        4 * ((∑ i, a i ^ 2) * ∑ i, ∑ I, f i I ^ 2) := by
  have h (x y x' y' u w : ℝ) : (1/2) * (x * y + q * u - (x' * y' + q * w)) ^ 2 ≤
      (u-w) ^ 2 + 2 * (x ^ 2 * y ^ 2) + 2 * (x' ^ 2 * y' ^ 2) := by
    have hq : q ^ 2 * (u-w) ^ 2 ≤ 1 * (u-w) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h₀ h₁) (sq_nonneg _)
    nlinarith only [hq,sq_nonneg (x*y - x'*y' - q*(u-w)),sq_nonneg (x*y + x'*y')]
  have hm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum
    fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) =>
      h (a i) (f j I) (a j) (f i I) (z i j I) (z j i I)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hm ⊢
  simp only [← Finset.mul_sum,← Finset.sum_mul] at hm ⊢
  have h₁ := mass a f
  have h₂ := mass' a f
  simp only [← Finset.mul_sum,← Finset.sum_mul] at h₁ h₂
  linarith only [hm,h₁,h₂]

theorem trace_cut (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    (∑ I, (∑ i, (a i * f i I + q * z i i I)) ^ 2) ≤
      2 * (∑ I, (∑ i, z i i I) ^ 2) + 2 * ((∑ i, a i ^ 2) * ∑ i, ∑ I, f i I ^ 2) := by
  have h (I : A) : (∑ i, (a i * f i I + q * z i i I)) ^ 2 ≤
      2 * (∑ i, z i i I) ^ 2 + 2 * ((∑ i, a i ^ 2) * ∑ i, f i I ^ 2) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun i => f i I
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have hq : q ^ 2 * (∑ i, z i i I) ^ 2 ≤ 1 * (∑ i, z i i I) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h₀ h₁) (sq_nonneg _)
    nlinarith only [hc,hq,sq_nonneg ((∑ i, a i * f i I) - q * ∑ i, z i i I)]
  refine (Finset.sum_le_sum fun I _ => h I).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_comm (f := fun I i => f i I ^ 2)]

end Sums

variable {E M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ,E) M} {p : M} {n : ℕ} (hg : IsRiemannian 𝓘(ℝ,E) g)
    {b : Basis ι ℝ E} {F : Field E M 0 (n+1)} {q : M → ℝ}

attribute [local instance] tangentFinite

local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem regular_smul (hF : RegularOn b ∞ F univ) (hq : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ q) :
    RegularOn b ∞ (q • F) univ := by
  intro χ hχ I J
  have hs := smooth_scalar b isOpen_univ hq.contMDiffOn
  refine ((hs χ hχ Fin.elim0 Fin.elim0).mul (hF χ hχ I J)).congr ?_
  intro z hz
  rw [inChart_scalar b hχ _ _ _ hz.1]
  simp only [inChart,Pi.smul_apply',map_smul,smul_eq_mul]

/-- The current vanishes wherever the field does. -/
theorem vector_zero (h : F p = 0) : vector hg b 0 F p = 0 := by
  have hz (Z : Tensor (TangentSpace I₀ p) 0 (n+2)) :
      product (0 : Tensor (TangentSpace I₀ p) 0 (n+1)) Z = 0 := by
    rw [product,TensorProduct.zero_tmul,map_zero]
  have hc := combine_add (hg.flat p) (0 : Fin (n+1)) 0 0
  rw [add_zero,left_eq_add] at hc
  have ht : vectorTensor hg b 0 F p = 0 := by
    rw [vectorTensor,h,hz]
    exact hc
  exact (congrArg (vectorEquiv (TangentSpace I₀ p)) ht).trans (map_zero _)

theorem jet_smul [Fintype κ] [DecidableEq κ] (e : Basis κ ℝ (TangentSpace 𝓘(ℝ,E) p))
    (hF : RegularOn b ∞ F univ) (hq : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ q) (i j : κ) (I : Fin n → κ) :
    jet e (covariantDerivative b hg.toSmoothMetric (q • F) p) i j I =
      mvfderiv I₀ q p (e i) * entry e (F p) j I +
        q p * jet e (covariantDerivative b hg.toSmoothMetric F p) i j I := by
  classical
  let X : TangentField E M := Function.update (0 : TangentField E M) p (e i)
  have h := covAlong_leibniz hg.toSmoothMetric X isOpen_univ (mem_univ p) hF hq.contMDiffOn
  simp only [covAlong,act,show X p = e i from Function.update_self ..] at h
  have hj (Z : Tensor (TangentSpace 𝓘(ℝ,E) p) 0 (n+2)) :
      jet e Z i j I = components e 0 _ (Tensor.insert 0 (e i) Z) (Fin.elim0,Fin.cons j I) :=
    (insert_basis e Z i Fin.elim0 (Fin.cons j I)).symm
  rw [hj,hj,covariantDerivative_insert,covariantDerivative_insert,h,map_add,map_smul,map_smul]
  rfl

/-- Pointwise form of the localized current identity. -/
theorem pointwise (hF : RegularOn b ∞ F univ) (hq : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ q)
    (hr : q p ∈ Icc (0:ℝ) 1) (e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ,E) p))
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) :
    let Z := covariantDerivative b hg.toSmoothMetric F p
    metricNorm (hg.flat p) (covariantDerivative b hg.toSmoothMetric (q • F) p) ^ 2 ≤
      hg.divergence (vector hg b 0 (q • F)) p +
      (metricNorm (hg.flat p) (alternate Z) ^ 2 +
        2 * metricNorm (hg.flat p) (tracePair (hg.flat p) Z) ^ 2 +
        currentCost n * (|gauss hg p| * metricNorm (hg.flat p) (F p) ^ 2)) +
      6 * ((∑ i, mvfderiv I₀ q p (e i) ^ 2) * metricNorm (hg.flat p) (F p) ^ 2) := by
  dsimp only
  have hN : metricNorm (hg.flat p) ((q • F) p) ^ 2 ≤ metricNorm (hg.flat p) (F p) ^ 2 := by
    rw [entry_sq _ e he,entry_sq _ e he]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => ?_
    rw [entry,Pi.smul_apply',map_smul,Pi.smul_apply,smul_eq_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1 hr.2)
  have hd := divergence_identity hg e (regular_smul hF hq) he
  have hc := (abs_le.mp (error_le hg (F := q • F) e he)).1
  have hc' : currentCost n * (|gauss hg p| * metricNorm (hg.flat p) ((q • F) p) ^ 2) ≤
      currentCost n * (|gauss hg p| * metricNorm (hg.flat p) (F p) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (abs_nonneg _))
      (currentCost_pos n).le
  have h₁ := skew_cut (fun i => mvfderiv I₀ q p (e i)) (entry e (F p))
    (jet e (covariantDerivative b hg.toSmoothMetric F p)) hr.1 hr.2
  have h₂ := trace_cut (fun i => mvfderiv I₀ q p (e i)) (entry e (F p))
    (jet e (covariantDerivative b hg.toSmoothMetric F p)) hr.1 hr.2
  simp only [← jet_smul hg e hF hq] at h₁ h₂
  rw [← alternate_sq (hg.flat p) e he,← alternate_sq (hg.flat p) e he,← entry_sq _ e he] at h₁
  rw [← trace_sq (hg.flat p) (hg.symm p) e he,← trace_sq (hg.flat p) (hg.symm p) e he,
    ← entry_sq _ e he] at h₂
  rw [← alternate_sq (hg.flat p) e he,← trace_sq (hg.flat p) (hg.symm p) e he] at hd
  linarith only [hd,hc,hc',h₁,h₂]

end Curvature.Optical.PlaneHodge
