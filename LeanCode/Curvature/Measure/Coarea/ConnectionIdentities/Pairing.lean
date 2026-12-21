import Curvature.Geometry.CapTransport
import Curvature.Tensor.Derivative.Moving
import Curvature.LinearAlgebra.Inverse

/-!
# Mixed tensor contractions in a moving basis

For st:coarea:connection-identities, both arrays in a contraction are
expressed in the same basis. If the metric has zero first derivative in
this basis, all vector and covector weights have zero first derivative.
-/

open Filter Module Set
open scoped Matrix.Norms.Elementwise ContDiff Topology
noncomputable section

namespace Curvature.Coarea.Connection
open Tensor Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

def contractPair (M : Matrix ι ι ℝ) (A B : Entries ι r s) : ℝ :=
  ∑ i : Index ι r s, ∑ j : Index ι r s,
    A i.1 i.2 * B j.1 j.2 * ((∏ k, M (i.1 k) (j.1 k)) * ∏ l, M⁻¹ (i.2 l) (j.2 l))

private theorem inverse_stationary {P : ℝ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (h : MatrixJet P M 0) (hm : M.det ≠ 0) :
    MatrixJet (fun t => (P t)⁻¹) M⁻¹ 0 := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ => fun i j => P t i j) (fun _ _ => 0) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h.deriv i)
  have hd : HasDerivAt P 0 0 := L.hasFDerivAt.comp_hasDerivAt 0 hc
  have hi := (contDiffOn_matrix_inv_elementwise (ι := ι)).contDiffAt
    ((isOpen_det_ne_zero ι).mem_nhds (show P 0 ∈ {A | A.det ≠ 0} by rw [h.value]; exact hm))
  have hi' := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [map_zero] at hi'
  refine ⟨by rw [h.value], fun i j => ?_⟩
  let C : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun A => A i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact C.hasFDerivAt.comp_hasDerivAt 0 hi'

theorem derivative_pair {P : ℝ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (h : MatrixJet P M 0) (hm : M.det ≠ 0)
    {A B : ℝ → Entries ι r s} {a b a' b' : Entries ι r s}
    (ha : MatrixJet A a a') (hb : MatrixJet B b b') :
    HasDerivAt (fun t => contractPair (P t) (A t) (B t))
      (contractPair M a' b + contractPair M a b') 0 := by
  have hi := inverse_stationary h hm
  have hw (i j : Index ι r s) : HasDerivAt
      (fun t => (∏ k, P t (i.1 k) (j.1 k)) * ∏ l, (P t)⁻¹ (i.2 l) (j.2 l)) 0 0 := by
    have H := ((h.power r).deriv i.1 j.1).mul ((hi.power s).deriv i.2 j.2)
    simpa only [powerDifferential, Matrix.of_apply, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_mul, add_zero, powerMatrix] using! H
  simp only [contractPair, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  simpa only [h.value, ha.value, hb.value, mul_zero, add_zero, add_mul] using!
    ((ha.deriv i.1 i.2).mul (hb.deriv j.1 j.2)).mul (hw i j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At every parameter where the moving frame exists, the contraction
equals the original pairing. -/
theorem move_pair (b : Basis ι ℝ E) (G : Form E)
    (hs : ∀ v w, G v w = G w v) (hg : G.IsInvertible)
    (A B : Entries ι r s) (L : Lin E E) (hL : L.IsInvertible) :
    contractPair (Matrix.of fun i j => G (L.inverse (b i)) (L.inverse (b j)))
      (Tensor.act (frameMatrix b L) (frameMatrix b L.inverse) A)
      (Tensor.act (frameMatrix b L) (frameMatrix b L.inverse) B) =
    contractPair (gram G b) A B := by
  let D := G.toBilinForm.toDual (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (by
    intro x hx
    apply hg.injective
    ext y
    rw [map_zero, zero_apply]
    exact hx y))
  let T (W : Entries ι r s) := (components b r s).symm fun i => W i.1 i.2
  obtain ⟨e, rfl⟩ := hL
  let c := b.map e.symm.toLinearEquiv
  have h₁ : transition b c = frameMatrix b e := by
    ext i j
    rw [transition_apply, frameMatrix_apply, Basis.dualBasis_apply, Basis.map_repr,
      Basis.dualBasis_apply]
    rfl
  have h₂ : transition c b = frameMatrix b e.toContinuousLinearMap.inverse := by
    ext i j
    rw [transition_apply, frameMatrix_apply, ContinuousLinearMap.inverse_equiv, Basis.map_apply]
    rfl
  have hc (W : Entries ι r s) (i : Fin r → ι) (j : Fin s → ι) :
      Tensor.act (frameMatrix b e) (frameMatrix b e.toContinuousLinearMap.inverse) W i j =
        components c r s (T W) (i,j) := by
    rw [components_transition b, h₁, h₂, act_apply]
    simp only [T, LinearEquiv.apply_symm_apply]
  have hb : (Matrix.of fun i j => D (b i) (b j)) = gram G b := by
    ext i j
    rw [Matrix.of_apply, gram_apply]
    rfl
  have hM : (Matrix.of fun i j => D (c i) (c j)) =
      Matrix.of fun i j => G (e.toContinuousLinearMap.inverse (b i))
        (e.toContinuousLinearMap.inverse (b j)) := by
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  have H := (metricPair_components c D hs (T A) (T B)).symm.trans
    (metricPair_components b D hs (T A) (T B))
  rw [hb, hM] at H
  simp only [contractPair, hc]
  simpa only [T, LinearEquiv.apply_symm_apply, Prod.mk.eta] using! H

end Curvature.Coarea.Connection
