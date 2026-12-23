import Curvature.Optical.FixedFace.Current.Identity

/-!
# The divergence estimate for the current in a frame, conclusion

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. The array form of the estimate of
`st:ordinary:current` on a domain with faces, with explicit ordered square sums.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedFace

open Chart (Form)

namespace Arrays

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The map with rows `u j = M b_j`. -/
def mat (u : Fin 3 → Fin 3 → ℝ) : V →ₗ[ℝ] V :=
  (b).toBasis.constr ℝ fun j => WithLp.toLp 2 (u j)

theorem mat_basis (u : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : mat u (b j) = WithLp.toLp 2 (u j) := by
  have h := (b).toBasis.constr_basis ℝ (fun j => (WithLp.toLp 2 (u j) : V)) j
  rwa [OrthonormalBasis.coe_toBasis] at h

theorem mat_apply (u : Fin 3 → Fin 3 → ℝ) (v : V) (a : Fin 3) :
    mat u v a = ∑ l, v l * u l a := by
  have hv : v = ∑ l, v l • b l := by
    conv_lhs => rw [← (b).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,mat_basis,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem inner_sum (x y : V) : ⟪x,y⟫ = ∑ a, x a * y a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]

theorem mapLength_mat (u : Fin 3 → Fin 3 → ℝ) :
    Current.mapLength b (mat u) = √(∑ j, ∑ a, u j a ^ 2) := by
  rw [Current.mapLength,Current.length]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mat_basis,EuclideanSpace.real_norm_sq_eq]

theorem pairLength_array (u : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Current.pairLength (fun i j => (WithLp.toLp 2 (u i j) : V)) =
      √(∑ i, ∑ j, ∑ a, u i j a ^ 2) := by
  rw [Current.pairLength]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [EuclideanSpace.real_norm_sq_eq]

variable {θ w : Fin 3 → Fin 3 → Fin 3 → ℝ} {f : Fin 3 → Fin 3 → ℝ}
  {df : Fin 3 → Fin 3 → Fin 3 → ℝ} {dd dθ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}

/-- The divergence estimate in arrays, with the exact principal part. -/
theorem estimate (hw : ∀ i l j, w i l j = -w i j l) (hθ : ∀ i l j, θ i l j = -θ i j l)
    (hdθ : ∀ i j l k, dθ i j l k = -dθ i j k l)
    (hd : ∀ i j k a, dd i j k a - dd j i k a = ∑ l, (w i l j - w j l i) * df l k a) :
    |∑ m, ((∑ j, ∑ a, (df m j a * P θ f df j m a + f j a * dP θ f df dd dθ m j m a -
        (df m m a * P θ f df j j a + f m a * dP θ f df dd dθ m j j a))) +
        (∑ j, ∑ a, (f j a * P θ f df j m a - f m a * P θ f df j j a)) * ∑ i, w i i m) -
      ((∑ i, ∑ j, ∑ a, P θ f df i j a ^ 2) -
        1/2 * (∑ i, ∑ j, ∑ a, (P θ f df i j a - P θ f df j i a) ^ 2) -
        ∑ a, (∑ i, P θ f df i i a) ^ 2)| ≤
    36 * (2 * √(∑ i, ∑ j, ∑ k, ∑ l, Ω θ w dθ i j l k ^ 2) * (∑ j, ∑ a, f j a ^ 2) +
      √(∑ i, ∑ j, ∑ l, (θ i l j - w i l j) ^ 2) * √(∑ j, ∑ a, f j a ^ 2) *
        √(∑ i, ∑ j, ∑ a, P θ f df i j a ^ 2)) := by
  let F := mat f
  let L := fun i => mat (P θ f df i)
  let Q := fun i j => (WithLp.toLp 2 (fun l => θ i l j - w i l j) : V)
  let N := fun i j k => (WithLp.toLp 2 (H θ w f df dd dθ i j k) : V)
  let R := fun i j => mat fun k l => Ω θ w dθ i j l k
  have hF (j) : F (b j) = WithLp.toLp 2 (f j) := mat_basis _ _
  have hL (i j) : L i (b j) = WithLp.toLp 2 (P θ f df i j) := mat_basis _ _
  have hR (i j k) : R i j (b k) = WithLp.toLp 2 (fun l => Ω θ w dθ i j l k) := mat_basis _ _
  have hN (i j k : Fin 3) : N i j k - N j i k = R i j (F (b k)) - F (R i j (b k)) := by
    apply PiLp.ext
    intro a
    rw [hF,hR]
    refine (commutator i j k a (hd i j k a)).trans ?_
    change _ = mat _ _ a - mat _ _ a
    rw [mat_apply,mat_apply,← Finset.sum_neg_distrib]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
    rw [Ω_skew hθ hdθ i j a l]
    ring
  have hQ (m j l : Fin 3) : (Q m j) l = θ m l j - w m l j := rfl
  have hG (m j a : Fin 3) : (Current.first b L m j + F (Q m j)) a =
      df m j a - (∑ l, w m l j * f l a) - ∑ l, θ m l a * f j l := by
    rw [Current.first,hL]
    change P θ f df m j a + mat f _ a = _
    rw [mat_apply,P]
    simp only [hQ,sub_mul,Finset.sum_sub_distrib]
    ring
  have hM (m j k a : Fin 3) : (N m j k + L j (Q m k)) a =
      dP θ f df dd dθ m j k a - (∑ l, w m l j * P θ f df l k a) -
        (∑ l, w m l k * P θ f df j l a) - ∑ l, θ m l a * P θ f df j k l := by
    change H θ w f df dd dθ m j k a + mat _ _ a = _
    rw [mat_apply,H]
    simp only [hQ,sub_mul,Finset.sum_sub_distrib]
    ring
  have hP (i j a : Fin 3) : Current.first b L i j a = P θ f df i j a := by
    rw [Current.first,hL]
  have hf (j a : Fin 3) : F (b j) a = f j a := by rw [hF]
  have hT (m j : Fin 3) : Current.differentiatedTerm b F L Q N m j =
      ∑ a, ((df m j a - (∑ l, w m l j * f l a) - ∑ l, θ m l a * f j l) * P θ f df j m a +
        f j a * (dP θ f df dd dθ m j m a - (∑ l, w m l j * P θ f df l m a) -
          (∑ l, w m l m * P θ f df j l a) - ∑ l, θ m l a * P θ f df j m l) -
        ((df m m a - (∑ l, w m l m * f l a) - ∑ l, θ m l a * f m l) * P θ f df j j a +
        f m a * (dP θ f df dd dθ m j j a - (∑ l, w m l j * P θ f df l j a) -
          (∑ l, w m l j * P θ f df j l a) - ∑ l, θ m l a * P θ f df j j l))) := by
    rw [Current.differentiatedTerm,inner_sum,inner_sum,inner_sum,inner_sum]
    simp only [hG,hM,hP,hf,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have hs : ∑ m, ∑ l, w m l m * (∑ j, ∑ a, (f j a * P θ f df j l a - f l a * P θ f df j j a)) +
      ∑ m, (∑ j, ∑ a, (f j a * P θ f df j m a - f m a * P θ f df j j a)) * ∑ i, w i i m = 0 := by
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [hw m l m]; ring
  have hE : ∑ m, ((∑ j, ∑ a, (df m j a * P θ f df j m a + f j a * dP θ f df dd dθ m j m a -
        (df m m a * P θ f df j j a + f m a * dP θ f df dd dθ m j j a))) +
        (∑ j, ∑ a, (f j a * P θ f df j m a - f m a * P θ f df j j a)) * ∑ i, w i i m) =
      ∑ m, ∑ j, Current.differentiatedTerm b F L Q N m j := by
    simp only [hT]
    rw [Finset.sum_add_distrib]
    have hc (m : Fin 3) := component (hw m) (hθ m) m f (df m) (P θ f df) (dP θ f df dd dθ m)
    simp only [hc]
    rw [Finset.sum_add_distrib,add_assoc,hs,add_zero]
  have hpr : Current.principal (Current.first b L) = (∑ i, ∑ j, ∑ a, P θ f df i j a ^ 2) -
        1/2 * (∑ i, ∑ j, ∑ a, (P θ f df i j a - P θ f df j i a) ^ 2) -
        ∑ a, (∑ i, P θ f df i i a) ^ 2 := by
    rw [Current.principal,Current.pairLength_sq,Current.pairLength_sq,
      EuclideanSpace.real_norm_sq_eq]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_) (congrArg _ (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_))) (Finset.sum_congr rfl fun a _ => ?_)
    · rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun a _ => by rw [hP]
    · rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Current.alternating,PiLp.sub_apply,hP,hP]
    · rw [Current.tracePart,WithLp.ofLp_sum,Finset.sum_apply]
      exact congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => hP i i a)
  have hest := Current.divergence_estimate b b F L Q R R
  rw [← Current.divergence_identity b F L Q N R R hN,hpr,← hE] at hest
  refine hest.trans (le_of_eq ?_)
  have h₁ : Current.curvatureLength b R = √(∑ i, ∑ j, ∑ k, ∑ l, Ω θ w dθ i j l k ^ 2) := by
    rw [Current.curvatureLength,Current.pairLength]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mapLength_mat,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  have h₂ : Current.mapLength b F = √(∑ j, ∑ a, f j a ^ 2) := mapLength_mat f
  have h₃ : Current.pairLength Q = √(∑ i, ∑ j, ∑ l, (θ i l j - w i l j) ^ 2) :=
    pairLength_array fun i j l => θ i l j - w i l j
  have h₄ : Current.pairLength (Current.first b L) = √(∑ i, ∑ j, ∑ a, P θ f df i j a ^ 2) := by
    rw [← pairLength_array]
    exact congrArg _ (funext fun i => funext fun j => hL i j)
  rw [h₁,h₂,h₃,h₄,Real.sq_sqrt (by positivity),Fintype.card_fin,← two_mul,
    show (4:ℝ) * ((3:ℕ):ℝ)^2 = 36 by norm_num]

end Arrays

end Curvature.Optical.FixedFace
