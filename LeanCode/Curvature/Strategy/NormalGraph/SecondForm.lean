import Curvature.Optical.Lapse.Leaf.Lengths
import Curvature.Strategy.Arrays
import Curvature.Strategy.NormalGraph.NormalData

/-!
# The second form of a leaf in the adapted frame

For `st:strategyoftheproof:normal-distortion:low-norms`. On a level of the clock the entries of the
second form are the boosts `(A_i)_{0j}` of the spatial connection, and its covariant derivative
subtracts one rotation term for each slot. With `|A|` counting each skew pair once this gives
`|k| ≤ |A|` and `|∇k| ≤ |∂A| + 2√2|A|²`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq arrayNorm_contract arrayNorm_reindex blockNorm
  threeNorm tensorBlock tensorThree)
open Harmonic (X)
open Optical.Lapse (arrayNorm_injective arrayNorm_three)
open Tensor (ofFormField covariantDerivative covAlong oneFormEquiv)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-- The sum over the independent pairs. -/
theorem sum_pair (f : Fin 4 → Fin 4 → ℝ) : ∑ a : Pair, f a.val.1 a.val.2 =
    f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  have h : ∑ a ∈ Finset.univ.filter (fun a : Fin 4 × Fin 4 => a.1 < a.2), f a.1 a.2 =
      ∑ a : Pair, f a.val.1 a.val.2 := Finset.sum_subtype _ (by simp) _
  rw [← h,show Finset.univ.filter (fun a : Fin 4 × Fin 4 => a.1 < a.2) =
    {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} by decide]
  simp [add_assoc]

universe u
variable (S : Slab.{u})

/-- The covariant derivative of the second form along a leaf, in the frame. -/
def dk (l i k : Fin 3) (p : S.M) : ℝ := S.d l.succ (S.conn i.succ 0 k.succ) p -
  ∑ m : Fin 3, S.conn l.succ m.succ i.succ p * S.conn m.succ 0 k.succ p -
  ∑ m : Fin 3, S.conn l.succ m.succ k.succ p * S.conn i.succ 0 m.succ p

theorem boost_len (p : S.M) :
    arrayNorm (fun a : Fin 3 × Fin 3 => S.conn a.1.succ 0 a.2.succ p) ≤ S.len S.A p := by
  let φ (a : Fin 3 × Fin 3) : Fin 3 × Pair := (a.1,⟨(0,a.2.succ),Fin.succ_pos _⟩)
  have hφ : Function.Injective φ := fun a b h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun c => c.2.val.2) h
    exact Prod.ext h₁ (Fin.succ_injective _ h₂)
  exact arrayNorm_injective hφ fun a => S.A a p

theorem boost_len_swap (p : S.M) :
    arrayNorm (fun a : Fin 3 × Fin 3 => S.conn a.2.succ 0 a.1.succ p) ≤ S.len S.A p :=
  (arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3))
    fun a => S.conn a.1.succ 0 a.2.succ p).trans_le (boost_len S p)

/-- The rotation entries count each skew pair twice. -/
theorem rotation_len (p : S.M) : arrayNorm (fun a : (Fin 3 × Fin 3) × Fin 3 =>
    S.conn a.1.1.succ a.2.succ a.1.2.succ p) ≤ √2 * S.len S.A p := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (S.len_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt zero_le_two,S.len_sq,arrayNorm_sq,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have h := sum_pair fun a b => S.conn l.succ a b p ^ 2
  change _ ≤ 2 * ∑ a : Pair, S.conn l.succ a.val.1 a.val.2 p ^ 2
  rw [h]
  simp only [Fin.sum_univ_three]
  have h₀ (i : Fin 4) := S.conn_diag l.succ i p
  have h₁ (i k : Fin 4) : S.conn l.succ i k p ^ 2 = S.conn l.succ k i p ^ 2 := by
    rw [S.conn_skew l.succ i k,neg_sq]
  have e₀ : (0 : Fin 3).succ = 1 := rfl
  have e₁ : (1 : Fin 3).succ = 2 := rfl
  have e₂ : (2 : Fin 3).succ = 3 := rfl
  rw [e₀,e₁,e₂,h₀,h₀,h₀,h₁ 2 1,h₁ 3 1,h₁ 3 2]
  nlinarith only [sq_nonneg (S.conn l.succ 0 1 p),sq_nonneg (S.conn l.succ 0 2 p),
    sq_nonneg (S.conn l.succ 0 3 p)]

theorem dk_len (p : S.M) : arrayNorm (fun a : Fin 3 × Fin 3 × Fin 3 => dk S a.1 a.2.1 a.2.2 p) ≤
    S.len (S.grad S.A) p + 2 * √2 * S.len S.A p ^ 2 := by
  have h₀ := S.len_nonneg S.A p
  let φ (a : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Pair :=
    (a.1,a.2.1,⟨(0,a.2.2.succ),Fin.succ_pos _⟩)
  have hφ : Function.Injective φ := fun a b h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun c => c.2.1) h
    have h₃ := congrArg (fun c => c.2.2.val.2) h
    exact Prod.ext h₁ (Prod.ext h₂ (Fin.succ_injective _ h₃))
  let r (a : (Fin 3 × Fin 3) × Fin 3) := S.conn a.1.1.succ a.2.succ a.1.2.succ p
  have hb : arrayNorm r * S.len S.A p ≤ √2 * S.len S.A p ^ 2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rotation_len S p) h₀
  have h₁ : arrayNorm (fun a : Fin 3 × Fin 3 × Fin 3 => ∑ m : Fin 3,
      S.conn a.1.succ m.succ a.2.1.succ p * S.conn m.succ 0 a.2.2.succ p) ≤
        √2 * S.len S.A p ^ 2 := by
    have h := arrayNorm_contract r fun a : Fin 3 × Fin 3 => S.conn a.1.succ 0 a.2.succ p
    rw [← arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (boost_len S p) (arrayNorm_nonneg _)).trans hb)
  have h₂ : arrayNorm (fun a : Fin 3 × Fin 3 × Fin 3 => ∑ m : Fin 3,
      S.conn a.1.succ m.succ a.2.2.succ p * S.conn a.2.1.succ 0 m.succ p) ≤
        √2 * S.len S.A p ^ 2 := by
    have h := arrayNorm_contract r fun a : Fin 3 × Fin 3 => S.conn a.2.succ 0 a.1.succ p
    let e : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3 :=
      ((Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin 3) (Fin 3))).trans
        (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm
    rw [← arrayNorm_reindex e] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (boost_len_swap S p) (arrayNorm_nonneg _)).trans hb)
  have h₃ : arrayNorm (fun a : Fin 3 × Fin 3 × Fin 3 =>
      S.d a.1.succ (S.conn a.2.1.succ 0 a.2.2.succ) p) ≤ S.len (S.grad S.A) p :=
    arrayNorm_injective hφ fun a => S.grad S.A a p
  refine (arrayNorm_three _ _ _).trans ?_
  linarith only [h₁,h₂,h₃]

section Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ}
    {j : N → S.M} (L : Connection.Level A₄ S₃ S.t s j)

include L in
/-- The entries of the second form are the boosts of the spatial connection. -/
theorem second_entry (x : N) (i k : Fin 3) :
    S.setting.leafK S₃ j x (S.setting.leafE S₃ j i x) (S.setting.leafE S₃ j k x) =
      S.conn i.succ 0 k.succ (j x) := by
  rw [S.setting.leafK_apply L,S.setting.push_leafE L,S.setting.push_leafE L]
  exact (S.conn_boost i k (j x)).symm

/-- The leaf length of the second form in the frame. -/
theorem second_length (x : N) :
    (S.setting.spatial L).tensorNorm (ofFormField (S.setting.leafK S₃ j) x) =
      arrayNorm fun a : Fin 3 × Fin 3 => S.conn a.1.succ 0 a.2.succ (j x) := by
  letI := tangent_finite S₃ x
  have h := DivCurl.tensorNorm_block (L := (S.setting.spatial L).flat x)
    (fun i k => S.setting.leafFrame_orthonormal L x i k) (ofFormField (S.setting.leafK S₃ j) x)
  refine h.trans ((DivCurl.blockNorm_eq _).trans (congrArg arrayNorm (funext fun a => ?_)))
  refine (DivCurl.tensorBlock_ofBilinear _ _ a.1 a.2).trans ?_
  rw [ContinuousLinearMap.toBilinForm_apply,S.setting.leafFrame_apply L,S.setting.leafFrame_apply L]
  exact second_entry S L x a.1 a.2

theorem second_le (x : N) :
    (S.setting.spatial L).tensorNorm (ofFormField (S.setting.leafK S₃ j) x) ≤ S.len S.A (j x) :=
  (second_length S L x).trans_le (boost_len S (j x))

end Level

end Curvature.Strategy.NormalGraph
