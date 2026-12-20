import Curvature.Geometry.ObserverComparison.Components

/-!
# Observer norm of tensor operations

Raising and lowering use the Lorentz metric, while the norm uses the
positive observer metric. The definitions of two-like-slot contractions
below also specify which positions remain after the first slot is moved.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}

def contractUpper (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (r+2)) (j : Fin (r+1)) :
    Tensor V (r+2) s →ₗ[ℝ] Tensor V r s :=
  (contract j 0).comp (lower L i 0).toLinearMap

def contractLower (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (s+2)) (j : Fin (s+1)) :
    Tensor V r (s+2) →ₗ[ℝ] Tensor V r s :=
  (contract 0 j).comp (lower L 0 i).symm.toLinearMap

theorem contractUpper_elementary (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (r+2)) (j : Fin (r+1))
    (v : Fin (r+2) → V) (w : Fin s → Dual ℝ V) :
    contractUpper L i j (elementary v w) =
      L (v i) (v (i.succAbove j)) • elementary ((v ∘ i.succAbove) ∘ j.succAbove) w := by
  rw [contractUpper, LinearMap.comp_apply, LinearEquiv.coe_coe, lower_elementary,
    contract_elementary, Fin.insertNth_apply_same]
  simp [Function.comp_def]

theorem contractLower_elementary (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (s+2)) (j : Fin (s+1))
    (v : Fin r → V) (w : Fin (s+2) → Dual ℝ V) :
    contractLower L i j (elementary v w) =
      w (i.succAbove j) (L.symm (w i)) • elementary v ((w ∘ i.succAbove) ∘ j.succAbove) := by
  rw [contractLower, LinearMap.comp_apply, LinearEquiv.coe_coe, raise_elementary,
    contract_elementary, Fin.insertNth_apply_same]
  simp [Function.comp_def]

end Curvature.Tensor

namespace Curvature.IsLorentzian
open Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {p : M} {T : TangentSpace I p} {r s r' s' : ℕ}

local notation "V" => TangentSpace I p

omit [IsManifold I 1 M] in
theorem adapted (hg : IsLorentzian I g) (ht : g p T T = -1) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ V, b ⟨0,hg.dim.trans' (by decide : 1 ≤ 2)⟩ = T ∧
      LorentzFrame (g p).toBilinForm b ⟨0,hg.dim.trans' (by decide : 1 ≤ 2)⟩ := by
  obtain ⟨_, hb⟩ := hg.frame p
  exact hb.adapt (hg.symm p) ht

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] in
theorem adapted_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V} {t : ι}
    (hb : LorentzFrame (g p).toBilinForm b t) (hT : b t = T) (X : V) :
    form (g p).toBilinForm T X X = ∑ i, (b.repr X i) ^ 2 := by
  rw [← hT]
  exact hb.ortho.squared X

theorem observerNorm_nonneg (hg : IsLorentzian I g) (ht : g p T T = -1) (F : Tensor V r s) :
    0 ≤ hg.observerNorm ht F := Real.sqrt_nonneg _

theorem observerSquared_product (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor V r s) (G : Tensor V r' s') :
    hg.observerSquared ht (Tensor.product F G) = hg.observerSquared ht F * hg.observerSquared ht G := by
  obtain ⟨b,hT,hb⟩ := hg.adapted ht
  rw [hg.observerSquared_ortho ht hb hT, hg.observerSquared_ortho ht hb hT,
    hg.observerSquared_ortho ht hb hT]
  exact Tensor.squareSum_product b F G

theorem observerNorm_product (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor V r s) (G : Tensor V r' s') :
    hg.observerNorm ht (Tensor.product F G) = hg.observerNorm ht F * hg.observerNorm ht G := by
  apply (sq_eq_sq₀ (hg.observerNorm_nonneg ht _) (mul_nonneg
    (hg.observerNorm_nonneg ht _) (hg.observerNorm_nonneg ht _))).mp
  rw [mul_pow, hg.observerNorm_sq, hg.observerNorm_sq, hg.observerNorm_sq, hg.observerSquared_product]

theorem observerSquared_lower (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+1)) (j : Fin (s+1)) (F : Tensor V (r+1) s) :
    hg.observerSquared ht (Tensor.lower (hg.flat p) i j F) = hg.observerSquared ht F := by
  obtain ⟨b,hT,hb⟩ := hg.adapted ht
  let t : Fin (finrank ℝ E) := ⟨0, by have := hg.dim; omega⟩
  let ε (a : Fin (finrank ℝ E)) := if a = t then (-1 : ℝ) else 1
  have hs (u v : V) : hg.flat p u v = hg.flat p v u := hg.symm p u v
  have hd (a k) : hg.flat p (b a) (b k) = if a = k then ε a else 0 := hb a k
  rw [hg.observerSquared_ortho ht hb hT, hg.observerSquared_ortho ht hb hT]
  exact Tensor.squareSum_lower b _ hs hd (fun a => by unfold ε; split <;> norm_num) _ _ _

theorem observerSquared_raise (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+1)) (j : Fin (s+1)) (F : Tensor V r (s+1)) :
    hg.observerSquared ht ((Tensor.lower (hg.flat p) i j).symm F) = hg.observerSquared ht F := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (hg.observerSquared_lower ht i j ((Tensor.lower (hg.flat p) i j).symm F)).symm

theorem observerNorm_lower (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+1)) (j : Fin (s+1)) (F : Tensor V (r+1) s) :
    hg.observerNorm ht (Tensor.lower (hg.flat p) i j F) = hg.observerNorm ht F :=
  congrArg Real.sqrt (hg.observerSquared_lower ht i j F)

theorem observerNorm_raise (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+1)) (j : Fin (s+1)) (F : Tensor V r (s+1)) :
    hg.observerNorm ht ((Tensor.lower (hg.flat p) i j).symm F) = hg.observerNorm ht F :=
  congrArg Real.sqrt (hg.observerSquared_raise ht i j F)

theorem observerNorm_contract (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+1)) (j : Fin (s+1)) (F : Tensor V (r+1) (s+1)) :
    hg.observerNorm ht (Tensor.contract i j F) ≤
      Real.sqrt (finrank ℝ E) * hg.observerNorm ht F := by
  obtain ⟨b,hT,hb⟩ := hg.adapted ht
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hg.observerNorm_nonneg ht _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hg.observerNorm_sq, hg.observerNorm_sq,
    hg.observerSquared_ortho ht hb hT, hg.observerSquared_ortho ht hb hT]
  simpa only [Tensor.squareSum, Fintype.card_fin] using Tensor.squareSum_contract b i j F

theorem observerNorm_contractUpper (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (r+2)) (j : Fin (r+1)) (F : Tensor V (r+2) s) :
    hg.observerNorm ht (Tensor.contractUpper (hg.flat p) i j F) ≤
      Real.sqrt (finrank ℝ E) * hg.observerNorm ht F := by
  have h := hg.observerNorm_contract ht j 0 (Tensor.lower (hg.flat p) i 0 F)
  rw [hg.observerNorm_lower] at h
  exact h

theorem observerNorm_contractLower (hg : IsLorentzian I g) (ht : g p T T = -1)
    (i : Fin (s+2)) (j : Fin (s+1)) (F : Tensor V r (s+2)) :
    hg.observerNorm ht (Tensor.contractLower (hg.flat p) i j F) ≤
      Real.sqrt (finrank ℝ E) * hg.observerNorm ht F := by
  have h := hg.observerNorm_contract ht 0 j ((Tensor.lower (hg.flat p) 0 i).symm F)
  rw [hg.observerNorm_raise] at h
  exact h

end Curvature.IsLorentzian
