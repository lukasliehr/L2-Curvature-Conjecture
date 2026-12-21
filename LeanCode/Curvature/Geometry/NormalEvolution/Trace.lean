import Curvature.Geometry.NormalEvolution.Basic
import Curvature.Geometry.RicciCoordinates.Basic

/-!
# Differentiating the inverse metric and the mean curvature

Lemma 10.50 (`st:fd010-1:normal-second-form`). Only derivatives in the
specified direction are used, including for the inverse metric.
-/

open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution
open RicciCoordinates (Mat coord)

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x t : P} {G K : P → Mat d} {n ρ : ℝ} {S E : Mat d}

private theorem duality (A B : Mat d) (hb : B.IsSymm) :
    (∑ i, ∑ j, A i j * B i j) = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (A i j * ·) (hb.apply j i)

private theorem pair_square (B K : Mat d) (hb : B.IsSymm) (hk : K.IsSymm) :
    (∑ i, ∑ j, (B * K * B) i j * K i j) = ∑ i, ∑ j, B i j * (K * B * K) i j := by
  have hs : (K * B * K).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, hk.eq, hb.eq, Matrix.mul_assoc]
  rw [duality _ _ hk, duality _ _ hs, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem inverse_evolution (hG : (G x).PosDef)
    (hg : ∀ i j, HasLineDerivAt ℝ (fun y => G y i j) (-2*n*K x i j) x t) :
    ∀ i j, HasLineDerivAt ℝ (fun y => (G y)⁻¹ i j)
      (2*n*((G x)⁻¹ * K x * (G x)⁻¹) i j) x t := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] Mat d :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f : ℝ → Mat d := fun r => G (x + r • t)
  have hf : HasDerivAt f ((-2*n) • K x) 0 := by
    have hc : HasDerivAt (fun r : ℝ => fun i j => G (x + r • t) i j)
        (fun i j => -2*n*K x i j) 0 :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hg i)
    exact L.hasFDerivAt.comp_hasDerivAt 0 hc
  have h0 : f 0 = G x := by simp [f]
  have hu : IsUnit (f 0) := h0.symm ▸ hG.isUnit
  have ha := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt 0 hf
  have hb : HasDerivAt (fun r => (f r)⁻¹) ((2*n) • ((G x)⁻¹ * K x * (G x)⁻¹)) 0 := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    rw [← h0, show Ring.inverse (f 0) = ↑(hu.unit⁻¹) from Ring.inverse_unit hu.unit]
    simpa only [Function.comp_def, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_smul, Matrix.smul_mul,
      neg_mul, mul_neg, neg_smul, neg_neg] using! ha
  exact fun i j => (coord i j).hasFDerivAt.comp_hasDerivAt 0 hb

theorem trace_evolution (hG : (G x).PosDef) (hK : (K x).IsSymm)
    (hg : ∀ i j, HasLineDerivAt ℝ (fun y => G y i j) (-2*n*K x i j) x t)
    (hk : ∀ i j, HasLineDerivAt ℝ (fun y => K y i j)
      (-S i j + n * E i j - n * (K x * (G x)⁻¹ * K x) i j) x t)
    (he : contract (G x) E = ρ) :
    (∀ i j, HasLineDerivAt ℝ (fun y => (G y)⁻¹ i j)
      (2*n*((G x)⁻¹ * K x * (G x)⁻¹) i j) x t) ∧
    HasLineDerivAt ℝ (fun y => contract (G y) (K y))
      (-contract (G x) S + n * normSq (G x) (K x) + n * ρ) x t := by
  have hi := inverse_evolution hG hg
  refine ⟨hi,?_⟩
  let B := (G x)⁻¹
  have hb : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian
  have hd (i j) : HasDerivAt (fun r : ℝ => (G (x + r • t))⁻¹ i j * K (x + r • t) i j)
      (2*n*((B * K x * B) i j * K x i j) +
      (-(B i j * S i j) + n * (B i j * E i j) - n * (B i j * (K x * B * K x) i j))) 0 := by
    have ha := HasDerivAt.mul (hi i j) (hk i j)
    simp only [zero_smul, add_zero] at ha
    convert ha using 1 <;> try rfl
    dsimp [B]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, pair_square B (K x) hb hK] at hsum
  rw [← he]
  unfold HasLineDerivAt normSq contract
  convert hsum using 1
  dsimp [B]
  ring

end Curvature.NormalEvolution
