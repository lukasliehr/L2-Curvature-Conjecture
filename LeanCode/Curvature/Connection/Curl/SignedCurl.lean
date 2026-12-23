import Curvature.Algebra.Components
import Curvature.Connection.Curl.SpatialWave

/-!
# The wave equation for the signed curl

Lemma `st:x3-040:signed-curl`. The frame commutator moves the wave operator past `e_j`, and the
wave equation for `A_l` gives `e_j □A_l`. Contraction with the alternating symbol only sees the
part that is antisymmetric in `j,l`. For the gradient `e_j e_l(Π - TA₀)` and for
`e_j[A_s,e_l A_s]` this part follows from the bracket of two spatial frame vectors, which has no
normal component.
-/

open Filter Matrix Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

/-! ### Contraction with the alternating symbol -/

section Alternating

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem epsilon_swap (i j l : Fin 3) : WeylArray.epsilon i j l = -WeylArray.epsilon i l j := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [WeylArray.epsilon, barL, barR]

theorem epsilon_first : WeylArray.epsilon 0 1 2 = 1 := by
  simp [WeylArray.epsilon, barL, barR]

/-- Only the antisymmetric part enters a contraction with the alternating symbol. -/
theorem epsilon_congr (i : Fin 3) {X Y : Fin 3 → Fin 3 → V}
    (h : ∀ j l, X j l - X l j = Y j l - Y l j) :
    ∑ j, ∑ l, WeylArray.epsilon i j l • X j l = ∑ j, ∑ l, WeylArray.epsilon i j l • Y j l := by
  have hs (Z : Fin 3 → Fin 3 → V) : (2 : ℝ) • ∑ j, ∑ l, WeylArray.epsilon i j l • Z j l =
      ∑ j, ∑ l, WeylArray.epsilon i j l • (Z j l - Z l j) := by
    have hc : ∑ j, ∑ l, WeylArray.epsilon i j l • Z l j =
        -∑ j, ∑ l, WeylArray.epsilon i j l • Z j l := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [epsilon_swap i l j, neg_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hc, two_smul, sub_neg_eq_add]
  refine smul_right_injective V (two_ne_zero' ℝ) ?_
  change (2 : ℝ) • _ = (2 : ℝ) • _
  rw [hs, hs]
  simp only [h]

end Alternating

namespace FrameAlgebra

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The wave operator as a real linear map. -/
def boxLinear : B →ₗ[ℝ] B where
  toFun := E.box
  map_add' f h := by
    simp only [box, ddiv, dOne]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_add]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact congrArg (sign μ • ·) (by ring)
  map_smul' c f := by
    simp only [box, ddiv, dOne, Derivation.map_smul, mul_smul_comm, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.smul_sum, ← smul_sub, smul_comm]

/-- The wave operator on the entries. -/
def boxM : Mat₄ B →ₗ[ℝ] Mat₄ B := E.boxLinear.mapMatrix

theorem boxM_apply (U : Mat₄ B) (u v : Fin 4) : E.boxM U u v = E.box (U u v) := rfl

/-- The frame commutator on the entries. -/
theorem Vacuum.box_matrix {E : FrameAlgebra B} (h : Vacuum E) (j : Fin 3) (U : Mat₄ B) :
    E.boxM (matD (E.d j) U) = matD (E.d j) (E.boxM U) +
      (2 : ℝ) • ∑ μ, ∑ l, (sign μ • E.A μ) l j.succ • matD (E.D μ) (matD (E.D l) U) +
      ∑ l, (E.Q - E.square) l j.succ • matD (E.D l) U := by
  ext u v
  have h2 (x : B) : (2 : ℝ) • x = 2 * x := by rw [Algebra.smul_def, map_ofNat]
  refine (h.box_derivative j.succ (U u v)).trans ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, matD_apply,
    boxM_apply, smul_eq_mul, h2, smul_mul_assoc, ← Finset.smul_sum]
  rfl

/-- The spatial frame derivatives commute up to the spatial part of their bracket. -/
theorem matD_space_space (j l : Fin 3) (U : Mat₄ B) :
    matD (E.d j) (matD (E.d l) U) - matD (E.d l) (matD (E.d j) U) =
      ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) U := by
  ext u v
  have h := E.bracket j.succ l.succ (U u v)
  rw [Fin.sum_univ_succ, E.entry_k', E.entry_k', E.k_symm j l, sub_self, zero_mul, zero_add] at h
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, matD_apply, smul_eq_mul]
  exact h

/-- The signed curl of the spatial connection. -/
def signedCurl (i : Fin 3) : Mat₄ B :=
  ∑ j, ∑ l, WeylArray.epsilon i j l • matD (E.d j) (E.A l.succ)

/-- The summand of the wave equation for the signed curl at the indices `j,l`. -/
def curlSummand (j l : Fin 3) : Mat₄ B :=
  (1 / 2 : ℝ) • ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) (E.P - matD E.T (E.A 0)) -
      (2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d s) (E.A l.succ)⁆) +
      ∑ s : Fin 3, ⁅matD (E.d j) (E.A s.succ), matD (E.d l) (E.A s.succ)⁆ +
      (1 / 2 : ℝ) • ∑ s : Fin 3,
        ⁅E.A s.succ, ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) (E.A s.succ)⁆ +
      (2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ∑ m : Fin 3, E.r s m l • matD (E.d s) (E.A m.succ)) +
      matD (E.d j) (E.waveRemainder l) +
      (2 : ℝ) • ∑ μ, ∑ m, (sign μ • E.A μ) m j.succ •
        matD (E.D μ) (matD (E.D m) (E.A l.succ)) +
    ∑ m, (E.Q - E.square) m j.succ • matD (E.D m) (E.A l.succ)

/-- The derivative of the spatial wave equation along `e_j`. -/
theorem Vacuum.derivative_box {E : FrameAlgebra B} (h : Vacuum E) (j l : Fin 3) :
    matD (E.d j) (E.boxM (E.A l.succ)) =
      matD (E.d j) (matD (E.d l) (E.P - matD E.T (E.A 0))) -
        (2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d s) (E.A l.succ)⁆) +
        matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d l) (E.A s.succ)⁆) +
        (2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ∑ m : Fin 3, E.r s m l • matD (E.d s) (E.A m.succ)) +
        matD (E.d j) (E.waveRemainder l) := by
  have hb : E.boxM (E.A l.succ) = matD (E.d l) (E.P - matD E.T (E.A 0)) -
      (2 : ℝ) • (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d s) (E.A l.succ)⁆) +
      (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d l) (E.A s.succ)⁆) +
      (2 : ℝ) • (∑ s : Fin 3, ∑ m : Fin 3, E.r s m l • matD (E.d s) (E.A m.succ)) +
      E.waveRemainder l := by
    have hs := h.box_space l
    change E.boxM (E.A l.succ) + _ - _ = _ at hs
    rw [map_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at hs
    rw [← hs]
    abel
  rw [hb]
  simp only [map_add, map_sub, map_smul]

/-- The antisymmetric part of `e_j[A_s,e_l A_s]`. -/
theorem curl_part (j l : Fin 3) :
    matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d l) (E.A s.succ)⁆) -
        matD (E.d l) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d j) (E.A s.succ)⁆) =
      (2 : ℝ) • ∑ s : Fin 3, ⁅matD (E.d j) (E.A s.succ), matD (E.d l) (E.A s.succ)⁆ +
        ∑ s : Fin 3, ⁅E.A s.succ, ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) (E.A s.succ)⁆ := by
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [matD_lie, matD_lie, ← E.matD_space_space, Bracket.sub_right,
    lie_swap (matD (E.d l) (E.A s.succ))]
  module

/-- The wave equation for the signed curl in the frame algebra. -/
theorem Vacuum.box_signedCurl {E : FrameAlgebra B} (h : Vacuum E) (i : Fin 3) :
    E.boxM (E.signedCurl i) = ∑ j, ∑ l, WeylArray.epsilon i j l • E.curlSummand j l := by
  have hl : E.boxM (E.signedCurl i) =
      ∑ j, ∑ l, WeylArray.epsilon i j l • E.boxM (matD (E.d j) (E.A l.succ)) := by
    simp only [signedCurl, map_sum, map_smul]
  rw [hl]
  let K (j l : Fin 3) : Mat₄ B := (2 : ℝ) • ∑ μ, ∑ m, (sign μ • E.A μ) m j.succ •
      matD (E.D μ) (matD (E.D m) (E.A l.succ)) +
    ∑ m, (E.Q - E.square) m j.succ • matD (E.D m) (E.A l.succ)
  let c (j l : Fin 3) : Mat₄ B :=
    ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) (E.P - matD E.T (E.A 0))
  let z (j l : Fin 3) : Mat₄ B :=
    ∑ s : Fin 3, ⁅matD (E.d j) (E.A s.succ), matD (E.d l) (E.A s.succ)⁆
  let w (j l : Fin 3) : Mat₄ B := ∑ s : Fin 3,
    ⁅E.A s.succ, ∑ m, (E.r j m l - E.r l m j) • matD (E.d m) (E.A s.succ)⁆
  let N (j l : Fin 3) : Mat₄ B :=
    -((2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d s) (E.A l.succ)⁆)) +
      (2 : ℝ) • matD (E.d j) (∑ s : Fin 3, ∑ m : Fin 3, E.r s m l • matD (E.d s) (E.A m.succ)) +
      matD (E.d j) (E.waveRemainder l) + K j l
  let x (j l : Fin 3) : Mat₄ B := matD (E.d j) (matD (E.d l) (E.P - matD E.T (E.A 0)))
  let y (j l : Fin 3) : Mat₄ B :=
    matD (E.d j) (∑ s : Fin 3, ⁅E.A s.succ, matD (E.d l) (E.A s.succ)⁆)
  have hL (j l : Fin 3) : E.boxM (matD (E.d j) (E.A l.succ)) = x j l + y j l + N j l := by
    rw [h.box_matrix, h.derivative_box]
    simp only [x, y, N, K]
    abel
  have hR (j l : Fin 3) : E.curlSummand j l =
      (1 / 2 : ℝ) • c j l + z j l + (1 / 2 : ℝ) • w j l + N j l := by
    simp only [curlSummand, c, z, w, N, K]
    abel
  have hx (j l : Fin 3) : x j l - x l j = c j l := E.matD_space_space j l _
  have hy (j l : Fin 3) : y j l - y l j = (2 : ℝ) • z j l + w j l := E.curl_part j l
  have hc (j l : Fin 3) : c l j = -c j l := by rw [← hx, ← hx, neg_sub]
  have hz (j l : Fin 3) : z l j = -z j l := by
    simp only [z, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => lie_swap _ _
  have hw (j l : Fin 3) : w l j = -w j l := by
    have h₁ := hy j l
    have h₂ := hy l j
    rw [hz] at h₂
    rw [eq_neg_iff_add_eq_zero]
    calc w l j + w j l =
          (y l j - y j l - (2 : ℝ) • -z j l) + (y j l - y l j - (2 : ℝ) • z j l) := by
          rw [h₁, h₂]
          abel
      _ = 0 := by module
  refine epsilon_congr i fun j l => ?_
  rw [hL, hL, hR, hR, hc j l, hz j l, hw j l]
  calc x j l + y j l + N j l - (x l j + y l j + N l j) =
        (x j l - x l j) + (y j l - y l j) + (N j l - N l j) := by abel
    _ = _ := by
      rw [hx, hy]
      module

end FrameAlgebra

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The signed curl `U_i = ∑ ε_{ijl} e_j A_l` of the spatial connection. -/
def signedCurl (i : Fin 3) (p : M) : Mat :=
  ∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon i j l • C.dMat j.succ (C.A l.succ) p

theorem evm_signedCurl (i : Fin 3) (p : M) :
    evm I p (C.algebra.signedCurl i) = C.signedCurl i p := by
  simp only [FrameAlgebra.signedCurl, signedCurl, frame_ev]

theorem smooth_signedCurl (i : Fin 3) : SmoothMatrix I (C.signedCurl i) := fun u v => by
  have h : (C.algebra.signedCurl i u v).1 = fun p => C.signedCurl i p u v :=
    funext fun p => congrArg (fun U : Mat => U u v) (C.evm_signedCurl i p)
  rw [← h]
  exact (C.algebra.signedCurl i u v).2

/-- **Lemma `st:x3-040:signed-curl`.** The wave operator acts on the entries of the signed curl.
The coefficients `r_j^m_l - r_l^m_j` are those of the bracket `[e_j,e_l]`, and the derivatives
along `e_j` act on the sums over the repeated indices. -/
theorem signed_curl_wave (hv : C.metric.Vacuum) (i : Fin 3) (p : M) :
    matrix C.box (C.signedCurl i) p = ∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon i j l •
      ((1 / 2 : ℝ) • (∑ m : Fin 3, (C.r j p m l - C.r l p m j) •
            C.dMat m.succ (fun q => C.Pi q - C.dMat 0 (C.A 0) q) p) -
          (2 : ℝ) • C.dMat j.succ (fun q =>
            ∑ s : Fin 3, comm (C.A s.succ q) (C.dMat s.succ (C.A l.succ) q)) p +
          (∑ s : Fin 3, comm (C.dMat j.succ (C.A s.succ) p) (C.dMat l.succ (C.A s.succ) p)) +
          (1 / 2 : ℝ) • (∑ s : Fin 3, comm (C.A s.succ p)
            (∑ m : Fin 3, (C.r j p m l - C.r l p m j) • C.dMat m.succ (C.A s.succ) p)) +
          (2 : ℝ) • C.dMat j.succ (fun q =>
            ∑ s : Fin 3, ∑ m : Fin 3, C.r s q m l • C.dMat s.succ (C.A m.succ) q) p +
          C.dMat j.succ (C.waveRemainder l) p +
          (2 : ℝ) • (∑ μ, ∑ m, C.raisedA μ p m j.succ •
            C.dMat μ (C.dMat m (C.A l.succ)) p) +
        ∑ m, (C.Q p - C.squareA p) m j.succ • C.dMat m (C.A l.succ) p) := by
  have h := congrArg (evm I p) ((C.algebra_vacuum hv).box_signedCurl i)
  have hb : evm I p (C.algebra.boxM (C.algebra.signedCurl i)) =
      matrix C.box (C.signedCurl i) p := by
    ext u v
    refine (C.ev_box p (C.algebra.signedCurl i u v)).trans ?_
    exact congrArg (fun f => C.box f p)
      (funext fun q => congrArg (fun U : Mat => U u v) (C.evm_signedCurl i q))
  have hA (μ m : Fin 4) (j : Fin 3) :
      ev I p ((sign μ • C.algebra.A μ) m j.succ) = C.raisedA μ p m j.succ := rfl
  have hQ (m : Fin 4) (j : Fin 3) : ev I p ((C.algebra.Q - C.algebra.square) m j.succ) =
      (C.Q p - C.squareA p) m j.succ := by
    rw [← C.evm_Q, ← C.evm_square]
    rfl
  have ha (U V : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) (q : M) :
      evm I q (U + V) = evm I q U + evm I q V := map_add _ _ _
  have hs (U V : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) (q : M) :
      evm I q (U - V) = evm I q U - evm I q V := map_sub _ _ _
  have hr (c : ℝ) (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) (q : M) :
      evm I q (c • U) = c • evm I q U := map_smul _ _ _
  have hS (n : ℕ) (U : Fin n → Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) (q : M) :
      evm I q (∑ i, U i) = ∑ i, evm I q (U i) := map_sum _ _ _
  have hf (f h : smoothAlgebra I M) : ev I p (f - h) = ev I p f - ev I p h := map_sub _ _ _
  rw [hb] at h
  rw [h]
  simp only [FrameAlgebra.curlSummand, ha, hs, hr, hS, hf, evm_smul, evm_comm, evm_D, evm_d, evm_T,
    evm_A, evm_P, ev_r, evm_waveRemainder, hA, hQ]
  rfl

end Setting

end Curvature.Connection
