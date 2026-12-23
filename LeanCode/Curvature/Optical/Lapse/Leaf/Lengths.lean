import Curvature.Green.LogLapse.Basic
import Curvature.Initial.RicciNorm
import Curvature.Optical.Lapse.Leaf.Entries

/-!
# Leaf lengths bounded by the connection arrays

For `st:fd109-1:lapse-leaf`. At every point of a leaf `|k| ≤ |A|` and `|∇k| ≤ |dA| + 2|A|²`, and the
Gauss equations give `|Ric(g)| ≤ |𝐑| + |A|²` and `|Rm(g)| ≤ |𝐑| + 2|A|²`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open DivCurl (arrayNorm arrayNorm_eq arrayNorm_nonneg arrayNorm_sq arrayNorm_add arrayNorm_reindex
  arrayNorm_product arrayNorm_contract blockNorm threeNorm spatialNorm tensorBlock tensorThree)

section Arrays
variable {I J : Type*} [Fintype I] [Fintype J]

theorem arrayNorm_injective {φ : J → I} (hφ : Function.Injective φ) (P : I → ℝ) :
    arrayNorm (P ∘ φ) ≤ arrayNorm P := by
  refine Real.sqrt_le_sqrt ?_
  classical
  calc ∑ j, (P ∘ φ) j ^ 2 = ∑ i ∈ Finset.univ.map ⟨φ,hφ⟩, P i ^ 2 := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ i, P i ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem arrayNorm_neg (P : I → ℝ) : arrayNorm (fun i => -P i) = arrayNorm P := by
  simp only [arrayNorm,neg_sq]

theorem arrayNorm_two (P Q : I → ℝ) : arrayNorm (fun i => P i - Q i) ≤ arrayNorm P + arrayNorm Q := by
  have h := arrayNorm_add P (fun i => -Q i)
  rw [arrayNorm_neg] at h
  exact h

theorem arrayNorm_three (P Q R : I → ℝ) :
    arrayNorm (fun i => P i - Q i - R i) ≤ arrayNorm P + arrayNorm Q + arrayNorm R :=
  (arrayNorm_two (fun i => P i - Q i) R).trans (by linarith only [arrayNorm_two P Q])

end Arrays

namespace Framed

open Bel (ChartPoint)
open Green.LogLapse (K dK R)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ}

/-- The Euclidean length of a finite array. -/
def len {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  arrayNorm fun i => U i z

theorem len_nonneg {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (z : ChartPoint) :
    0 ≤ len U z := arrayNorm_nonneg _

theorem kk_len (hz : z ∈ slab s) :
    arrayNorm (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z) ≤ len B.spatial z := by
  let φ (p : Fin 3 × Fin 3) : Fin 3 × Fin 4 × Fin 4 := (p.1,0,p.2.succ)
  have hφ : Function.Injective φ := fun p q h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a => a.2.2) h
    exact Prod.ext h₁ (Fin.succ_injective _ h₂)
  have he : (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z) =
      fun p => -((fun a => B.spatial a z) ∘ φ) p := funext fun p => B.kk_eq hz p.1 p.2
  rw [he,arrayNorm_neg]
  exact arrayNorm_injective hφ _

theorem kk_len_swap : arrayNorm (fun p : Fin 3 × Fin 3 => B.kk p.2 p.1 z) =
    arrayNorm (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z) :=
  arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.kk p.1 p.2 z

/-- The rotation entries `r_ℓ^m_i` with the contracted index last. -/
theorem rotation_len : arrayNorm (fun p : (Fin 3 × Fin 3) × Fin 3 =>
    B.A p.1.1.succ z p.2.succ p.1.2.succ) ≤ len B.spatial z := by
  let φ (p : (Fin 3 × Fin 3) × Fin 3) : Fin 3 × Fin 4 × Fin 4 := (p.1.1,p.2.succ,p.1.2.succ)
  have hφ : Function.Injective φ := fun p q h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a => a.2.1) h
    have h₃ := congrArg (fun a => a.2.2) h
    exact Prod.ext (Prod.ext h₁ (Fin.succ_injective _ h₃)) (Fin.succ_injective _ h₂)
  exact arrayNorm_injective hφ fun a => B.spatial a z

theorem dkk_len (hz : z ∈ slab s) :
    arrayNorm (fun p : Fin 3 × Fin 3 × Fin 3 => B.dkk p.1 p.2.1 p.2.2 z) ≤
      len (B.d B.spatial) z + 2 * len B.spatial z ^ 2 := by
  have h₀ := len_nonneg B.spatial z
  have hk := B.kk_len hz
  have hr := B.rotation_len (z := z)
  let φ (p : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 4 × Fin 4 := (p.1,p.2.1,0,p.2.2.succ)
  have hφ : Function.Injective φ := fun p q h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a => a.2.1) h
    have h₃ := congrArg (fun a => a.2.2.2) h
    exact Prod.ext h₁ (Prod.ext h₂ (Fin.succ_injective _ h₃))
  let P (p : Fin 3 × Fin 3 × Fin 3) := -B.d B.spatial (φ p) z
  let Q (p : Fin 3 × Fin 3 × Fin 3) := ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.1.succ * B.kk m p.2.2 z
  let Q' (p : Fin 3 × Fin 3 × Fin 3) := ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.2.succ * B.kk p.2.1 m z
  have hP : arrayNorm P ≤ len (B.d B.spatial) z := by
    rw [show P = fun p => -((fun a => B.d B.spatial a z) ∘ φ) p from rfl,arrayNorm_neg]
    exact arrayNorm_injective hφ _
  have hQ : arrayNorm Q ≤ len B.spatial z ^ 2 := by
    have h₁ := arrayNorm_contract (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ)
      (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z)
    rw [← arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm] at h₁
    exact h₁.trans ((mul_le_mul hr hk (arrayNorm_nonneg _) h₀).trans_eq (sq _).symm)
  have hQ' : arrayNorm Q' ≤ len B.spatial z ^ 2 := by
    have h₁ := arrayNorm_contract (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ)
      (fun p : Fin 3 × Fin 3 => B.kk p.2 p.1 z)
    let e : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3 :=
      ((Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin 3) (Fin 3))).trans
        (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm
    rw [← arrayNorm_reindex e,B.kk_len_swap] at h₁
    exact h₁.trans ((mul_le_mul hr hk (arrayNorm_nonneg _) h₀).trans_eq (sq _).symm)
  have h := arrayNorm_three P Q Q'
  refine (le_of_eq ?_).trans (h.trans (by linarith only [hP,hQ,hQ']))
  rfl

section Leaf
variable (ht : t ∈ Icc 0 s) (x : X)

/-- The adapted frame of a leaf. -/
def frameAt : DivCurl.Frame (B.leaf_riemannian ht) x := ⟨B.leafFrame ⟨ht,mem_univ _⟩,B.leafFrame_ortho ⟨ht,mem_univ _⟩⟩

theorem frameAt_apply (i : Fin 3) : (B.frameAt ht x).val i = (B.e i.succ (t,x)).2 :=
  B.leafFrame_apply ⟨ht,mem_univ _⟩ i

theorem second_entry (i j : Fin 3) :
    B.product.k (t,x) ((B.frameAt ht x).val i) ((B.frameAt ht x).val j) = B.kk i j (t,x) := by
  rw [B.frameAt_apply,B.frameAt_apply,product_k]
  rfl

theorem K_eq : K (B.leaf_riemannian ht) (B.leafK t) x = arrayNorm fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 (t,x) := by
  letI := tangent_finite S x
  have h := DivCurl.tensorNorm_block (L := (B.leaf_riemannian ht).flat x) (fun i j => (B.frameAt ht x).property i j)
    (B.leafK t x)
  refine h.trans ((DivCurl.blockNorm_eq _).trans (congrArg arrayNorm (funext fun p => ?_)))
  exact (DivCurl.tensorBlock_ofBilinear _ _ p.1 p.2).trans (B.second_entry ht x p.1 p.2)

theorem K_le : K (B.leaf_riemannian ht) (B.leafK t) x ≤ len B.spatial (t,x) :=
  (B.K_eq ht x).trans_le (B.kk_len ⟨ht,mem_univ _⟩)

private theorem threeNorm_eq (C : ThreeArray (Fin 3)) :
    threeNorm C = arrayNorm fun p : Fin 3 × Fin 3 × Fin 3 => C p.1 p.2.1 p.2.2 := by
  rw [threeNorm,arrayNorm]
  simp only [Fintype.sum_prod_type]

theorem dK_le : dK (B.leaf_riemannian ht) (B.leafK t) x ≤ len (B.d B.spatial) (t,x) + 2 * len B.spatial (t,x) ^ 2 := by
  have h := DivCurl.tensorNorm_three (L := (B.leaf_riemannian ht).flat x) (fun i j => (B.frameAt ht x).property i j)
    (Tensor.covariantDerivative Initial.basis (B.leaf_riemannian ht).toSmoothMetric (B.leafK t) x)
  refine h.trans_le ?_
  rw [threeNorm_eq]
  refine (le_of_eq (congrArg arrayNorm (funext fun p => ?_))).trans (B.dkk_len ⟨ht,mem_univ _⟩)
  exact B.covariant_entries ht x p.1 p.2.1 p.2.2

theorem product_time (i : Fin 3) : ((0:ℝ),(B.frameAt ht x).val i) = B.e i.succ (t,x) := by
  rw [B.frameAt_apply]
  exact (B.e_succ ⟨ht,mem_univ _⟩ i).symm

/-- The contracted Gauss equation in the frame. -/
theorem ricci_entry (hv : B.Vacuum) (hm : B.Maximal) (i j : Fin 3) :
    (B.leaf_riemannian ht).toSmoothMetric.ricciValue x ((B.frameAt ht x).val i)
      ((B.frameAt ht x).val j) =
        B.R (0,i.succ,0,j.succ) (t,x) + ∑ m, B.kk i m (t,x) * B.kk j m (t,x) := by
  have h := ReferenceLapse.NormalEquation.ricci_leaf (B.product_vacuum hv) (B.product_maximal hm) ht x
    ((B.frameAt ht x).val i) ((B.frameAt ht x).val j) (b := (B.frameAt ht x).val)
    (B.frameAt ht x).property
  refine h.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => ?_))
  · let E (a : Fin 3) : X := (B.frameAt ht x).val a
    have hE (a : Fin 3) : ((0:ℝ),E a) = B.e a.succ (t,x) := B.product_time ht x a
    refine (B.product_four _ _ _ _ _).trans ?_
    change B.four (t,x) (B.T (t,x)) (0,E i) (B.T (t,x)) (0,E j) = _
    rw [hE,hE,← B.e_zero ⟨ht,mem_univ _⟩]
    rfl
  · exact congrArg₂ (· * ·) (B.second_entry ht x i m) (B.second_entry ht x j m)

theorem R_le (hv : B.Vacuum) (hm : B.Maximal) : R (B.leaf_riemannian ht) x ≤ len B.R (t,x) + len B.spatial (t,x) ^ 2 := by
  letI := tangent_finite S x
  have h := DivCurl.tensorNorm_block (L := (B.leaf_riemannian ht).flat x)
    (fun i j => (B.frameAt ht x).property i j) ((B.leaf_riemannian ht).ricciJetTensor 0 x)
  refine h.trans_le ?_
  let z : Bel.ChartPoint := (t,x)
  have hz : z ∈ slab s := ⟨ht,mem_univ _⟩
  let φ (p : Fin 3 × Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0,p.1.succ,0,p.2.succ)
  have hφ : Function.Injective φ := fun p q h => by
    have h₁ := congrArg (fun a => a.2.1) h
    have h₂ := congrArg (fun a => a.2.2.2) h
    exact Prod.ext (Fin.succ_injective _ h₁) (Fin.succ_injective _ h₂)
  let Q (p : Fin 3 × Fin 3) := ∑ m : Fin 3, B.kk p.1 m z * B.kk p.2 m z
  have hQ : arrayNorm Q ≤ len B.spatial z ^ 2 := by
    have h₁ := arrayNorm_contract (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z)
      (fun p : Fin 3 × Fin 3 => B.kk p.2 p.1 z)
    rw [B.kk_len_swap] at h₁
    exact h₁.trans ((mul_le_mul (B.kk_len hz) (B.kk_len hz) (arrayNorm_nonneg _)
      (len_nonneg _ _)).trans_eq (sq _).symm)
  have he : (fun p : Fin 3 × Fin 3 => tensorBlock (B.frameAt ht x).val
      ((B.leaf_riemannian ht).ricciJetTensor 0 x) p.1 p.2) =
        ((fun a => B.R a z) ∘ φ) + Q := by
    funext p
    rw [Pi.add_apply]
    refine Eq.trans ?_ (B.ricci_entry ht x hv hm p.1 p.2)
    rw [DivCurl.tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,
      ← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
    rfl
  rw [DivCurl.blockNorm_eq,he]
  exact (arrayNorm_add _ _).trans (add_le_add (arrayNorm_injective hφ fun a => B.R a z) hQ)

/-- The uncontracted Gauss equation in the frame. -/
theorem riemann_entry (i j p l : Fin 3) :
    (B.leaf_riemannian ht).toSmoothMetric.four x ((B.frameAt ht x).val i)
      ((B.frameAt ht x).val j) ((B.frameAt ht x).val p) ((B.frameAt ht x).val l) =
        B.R (i.succ,j.succ,p.succ,l.succ) (t,x) - B.kk i p (t,x) * B.kk j l (t,x) +
          B.kk i l (t,x) * B.kk j p (t,x) := by
  have h := ReferenceLapse.NormalEquation.gauss (D := B.product) ht x ((B.frameAt ht x).val i)
    ((B.frameAt ht x).val j) ((B.frameAt ht x).val p) ((B.frameAt ht x).val l)
  refine h.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_)
  · let E (a : Fin 3) : X := (B.frameAt ht x).val a
    have hE (a : Fin 3) : ((0:ℝ),E a) = B.e a.succ (t,x) := B.product_time ht x a
    refine (B.product_four _ _ _ _ _).trans ?_
    change B.four (t,x) (0,E i) (0,E j) (0,E p) (0,E l) = _
    rw [hE,hE,hE,hE]
    rfl
  · exact congrArg₂ (· * ·) (B.second_entry ht x i p) (B.second_entry ht x j l)
  · exact congrArg₂ (· * ·) (B.second_entry ht x i l) (B.second_entry ht x j p)

/-- The ordered four-slot length of the leaf curvature. -/
theorem riemann_le : (B.leaf_riemannian ht).tensorNorm ((B.leaf_riemannian ht).jetTensor 0 x) ≤
    len B.R (t,x) + 2 * len B.spatial (t,x) ^ 2 := by
  rw [Initial.RicciNorm.riemann (B.leaf_riemannian ht) (B.frameAt ht x).property]
  let z : Bel.ChartPoint := (t,x)
  have hz : z ∈ slab s := ⟨ht,mem_univ _⟩
  let φ (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    (p.1.succ,p.2.1.succ,p.2.2.1.succ,p.2.2.2.succ)
  have hφ : Function.Injective φ := fun p q h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a => a.2.1) h
    have h₃ := congrArg (fun a => a.2.2.1) h
    have h₄ := congrArg (fun a => a.2.2.2) h
    exact Prod.ext (Fin.succ_injective _ h₁) (Prod.ext (Fin.succ_injective _ h₂)
      (Prod.ext (Fin.succ_injective _ h₃) (Fin.succ_injective _ h₄)))
  let κ (p : Fin 3 × Fin 3) := B.kk p.1 p.2 z
  let G (q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) := κ q.1 * κ q.2
  have hG : arrayNorm G ≤ len B.spatial z ^ 2 := by
    rw [show G = fun q => κ q.1 * κ q.2 from rfl,arrayNorm_product]
    exact (mul_le_mul (B.kk_len hz) (B.kk_len hz) (arrayNorm_nonneg _)
      (len_nonneg _ _)).trans_eq (sq _).symm
  let P (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) := G ((p.1,p.2.2.1),(p.2.1,p.2.2.2))
  let P' (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) := G ((p.1,p.2.2.2),(p.2.1,p.2.2.1))
  have hP : arrayNorm P ≤ len B.spatial z ^ 2 := by
    refine (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      ((p.1,p.2.2.1),(p.2.1,p.2.2.2))) (fun p q h => ?_) G).trans hG
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2.1 (Prod.ext h.1.2 h.2.2))
  have hP' : arrayNorm P' ≤ len B.spatial z ^ 2 := by
    refine (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      ((p.1,p.2.2.2),(p.2.1,p.2.2.1))) (fun p q h => ?_) G).trans hG
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2.1 (Prod.ext h.2.2 h.1.2))
  have he : spatialNorm (Initial.RicciNorm.array (B.leaf_riemannian ht) x (B.frameAt ht x).val) =
      arrayNorm fun p => ((fun a => B.R a z) ∘ φ) p - P p - (fun p => -P' p) p := by
    rw [spatialNorm,arrayNorm]
    simp only [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
    refine congrArg (· ^ 2) ((B.riemann_entry ht x i j p l).trans ?_)
    change _ = B.R (i.succ,j.succ,p.succ,l.succ) z - B.kk i p z * B.kk j l z -
      -(B.kk i l z * B.kk j p z)
    ring
  rw [he]
  refine (arrayNorm_three _ _ _).trans ?_
  rw [arrayNorm_neg]
  have h₁ := arrayNorm_injective hφ fun a => B.R a z
  change _ ≤ len B.R z + _
  have h₂ : arrayNorm ((fun a => B.R a z) ∘ φ) ≤ len B.R z := h₁
  linarith only [h₂,hP,hP']

end Leaf

end Framed
end Curvature.Optical.Lapse
