import Curvature.Cartan.Remainder.Components
import Curvature.Recovery.Order.Quantities

/-!
# Arrays at corresponding points of two clocks

For `st:fd180-7:cartan`. Two connection settings are matched along a family of pairs of points if
the frame derivatives of corresponding scalars and the entries of the connection agree up to the
signs `s_μ` of the frame vectors, where the spatial vectors have the sign one. Then every entry of
the fields `A, A₀, 𝐀, 𝐑, a, k, B, E_j` and of the Cartan remainder `Z` agrees up to a fixed sign.
The sign does not change under spatial words and gets the factor `s₀` under a normal derivative. In
particular the lengths of all these arrays agree.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

open Cartan (Potential)
open Cartan.Remainder (remainderArray)
open Connection (D Mat Setting matrix)
open Connection.Words (composite_smooth)
open DivCurl (arrayNorm)
open Recovery
open Recovery.LapseWords (dW)

/-! ### Fixed signs of the entries -/

/-- The array `U` at the point `F z` is the array `U₀` at the point `F₀ z` up to the fixed sign
`ε b` of the entry `b`. -/
structure Signed {Z M₀ M κ : Type*} (F₀ : Z → M₀) (F : Z → M) (ε : κ → ℝ) (U₀ : M₀ → κ → ℝ)
    (U : M → κ → ℝ) : Prop where
  square : ∀ b, ε b * ε b = 1
  value : ∀ z b, U (F z) b = ε b * U₀ (F₀ z) b

/-- The arrays have the same length at corresponding points. -/
theorem Signed.length {Z M₀ M κ : Type*} [Fintype κ] {F₀ : Z → M₀} {F : Z → M} {ε : κ → ℝ}
    {U₀ : M₀ → κ → ℝ} {U : M → κ → ℝ} (h : Signed F₀ F ε U₀ U) (z : Z) :
    arrayNorm (U (F z)) = arrayNorm (U₀ (F₀ z)) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun b _ => ?_)
  rw [h.value,mul_pow,sq (ε b),h.square,one_mul]

/-! ### Matched settings -/

variable {E₀ H₀ M₀ E H M Z κ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ}

/-- The settings `C₀` and `C` correspond along the pairs of points `F₀ z`, `F z`, with the signs `s`
of the frame vectors. -/
structure Matched (C₀ : Setting I₀ g₀ t₀) (C : Setting I g t) (F₀ : Z → M₀) (F : Z → M)
    (s : Fin 4 → ℝ) : Prop where
  square : ∀ μ, s μ * s μ = 1
  spatial : ∀ i : Fin 3, s i.succ = 1
  derivative : ∀ {f₀ : M₀ → ℝ} {f : M → ℝ}, SmoothScalar I₀ f₀ → SmoothScalar I f → ∀ c : ℝ,
    (∀ z, f (F z) = c * f₀ (F₀ z)) →
      ∀ μ z, D I (C.e μ) f (F z) = s μ * c * D I₀ (C₀.e μ) f₀ (F₀ z)
  connection : ∀ μ z α β, C.A μ (F z) α β = s μ * s α * s β * C₀.A μ (F₀ z) α β

namespace Matched

variable {C₀ : Setting I₀ g₀ t₀} {C : Setting I g t} {F₀ : Z → M₀} {F : Z → M} {s : Fin 4 → ℝ}
  (h : Matched C₀ C F₀ F s)
include h

section Scalars

variable {f₀ : M₀ → ℝ} {f : M → ℝ} (h₀ : SmoothScalar I₀ f₀) (h₁ : SmoothScalar I f) {c : ℝ}
  (hc : ∀ z, f (F z) = c * f₀ (F₀ z))
include h₀ h₁ hc

theorem spatial_derivative (i : Fin 3) (z : Z) : C.d f (F z) i = c * C₀.d f₀ (F₀ z) i := by
  refine (h.derivative h₀ h₁ c hc i.succ z).trans ?_
  rw [h.spatial,one_mul]
  rfl

/-- The ordered spatial derivatives keep the sign of the scalar. -/
theorem word (W : List (Fin 3)) : ∀ z, dW C W f (F z) = c * dW C₀ W f₀ (F₀ z) := by
  induction W with
  | nil => exact hc
  | cons i W ih =>
    intro z
    have e₀ : SmoothScalar I₀ (dW C₀ W f₀) := composite_smooth (fun i => C₀.smooth i.succ) W h₀
    have e₁ : SmoothScalar I (dW C W f) := composite_smooth (fun i => C.smooth i.succ) W h₁
    change C.d (dW C W f) (F z) i = c * C₀.d (dW C₀ W f₀) (F₀ z) i
    exact h.spatial_derivative e₀ e₁ ih i z

/-- The leaf Laplacian keeps the sign of the scalar. -/
theorem lap (z : Z) : C.lap f (F z) = c * C₀.lap f₀ (F₀ z) := by
  have hr (i j l : Fin 3) : C.r i (F z) j l = C₀.r i (F₀ z) j l := by
    refine (h.connection i.succ z j.succ l.succ).trans ?_
    rw [h.spatial,h.spatial,h.spatial,one_mul,one_mul,one_mul]
    rfl
  have h₂ (i : Fin 3) : C.d (fun q => C.d f q i) (F z) i =
      c * C₀.d (fun q => C₀.d f₀ q i) (F₀ z) i :=
    h.spatial_derivative (h₀.directional (C₀.smooth i.succ)) (h₁.directional (C.smooth i.succ))
      (h.spatial_derivative h₀ h₁ hc i) i z
  rw [Setting.lap,Setting.lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Setting.spatialHessian,Setting.spatialHessian,h₂,mul_sub,Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [hr,h.spatial_derivative h₀ h₁ hc]
  ring

end Scalars

section Arrays

variable {ε : κ → ℝ} {U₀ : M₀ → κ → ℝ} {U : M → κ → ℝ} (h₀ : SmoothArray I₀ U₀)
  (h₁ : SmoothArray I U) (r : Signed F₀ F ε U₀ U)
include h₀ h₁ r

theorem grad : Signed F₀ F (fun a : Fin 3 × κ => ε a.2) (grad C₀ U₀) (grad C U) :=
  ⟨fun a => r.square a.2,fun z a =>
    h.spatial_derivative (h₀ a.2) (h₁ a.2) (fun z => r.value z a.2) a.1 z⟩

theorem time : Signed F₀ F (fun b => s 0 * ε b) (time C₀ U₀) (time C U) :=
  ⟨fun b => by rw [mul_mul_mul_comm,h.square,r.square,one_mul],fun z b =>
    h.derivative (h₀ b) (h₁ b) (ε b) (fun z => r.value z b) 0 z⟩

theorem jet (n : ℕ) :
    Signed F₀ F (fun a : (Fin n → Fin 3) × κ => ε a.2) (jet C₀ n U₀) (jet C n U) :=
  ⟨fun a => r.square a.2,fun z a => (jet_apply C n (F z) a.1 a.2).trans
    ((h.word (h₀ a.2) (h₁ a.2) (fun z => r.value z a.2) (List.ofFn a.1) z).trans
      (congrArg (ε a.2 * ·) (jet_apply C₀ n (F₀ z) a.1 a.2).symm))⟩

/-- The array of a single ordered spatial word. -/
theorem word_array (W : List (Fin 3)) : Signed F₀ F ε (fun p b => dW C₀ W (fun q => U₀ q b) p)
    fun p b => dW C W (fun q => U q b) p :=
  ⟨r.square,fun z b => h.word (h₀ b) (h₁ b) (fun z => r.value z b) W z⟩

end Arrays

/-! ### The connection and the curvature -/

private theorem pair_square (α β : Fin 4) : s α * s β * (s α * s β) = 1 := by
  rw [mul_mul_mul_comm,h.square,h.square,one_mul]

/-- The exterior derivative of a triple with the signs of the connection. -/
theorem form {V₀ : Fin 4 → M₀ → Mat} {V : Fin 4 → M → Mat}
    (h₀ : ∀ a α β, SmoothScalar I₀ fun p => V₀ a p α β)
    (h₁ : ∀ a α β, SmoothScalar I fun p => V a p α β)
    (hV : ∀ a z α β, V a (F z) α β = s a * s α * s β * V₀ a (F₀ z) α β) (a b : Fin 4) (z : Z)
    (α β : Fin 4) :
    (matrix (D I (C.e a)) (V b) (F z) - matrix (D I (C.e b)) (V a) (F z) -
      (∑ e, C.structureCoeff a b e (F z) • C.A e (F z)) +
        Connection.comm (C.A a (F z)) (C.A b (F z))) α β =
    s a * s b * (s α * s β) * (matrix (D I₀ (C₀.e a)) (V₀ b) (F₀ z) -
      matrix (D I₀ (C₀.e b)) (V₀ a) (F₀ z) -
        (∑ e, C₀.structureCoeff a b e (F₀ z) • C₀.A e (F₀ z)) +
          Connection.comm (C₀.A a (F₀ z)) (C₀.A b (F₀ z))) α β := by
  have hD (a b : Fin 4) : matrix (D I (C.e a)) (V b) (F z) α β =
      s a * (s b * s α * s β) * matrix (D I₀ (C₀.e a)) (V₀ b) (F₀ z) α β :=
    h.derivative (h₀ b α β) (h₁ b α β) _ (fun z => hV b z α β) a z
  have hS : (∑ e, C.structureCoeff a b e (F z) • C.A e (F z)) α β =
      s a * s b * (s α * s β) * (∑ e, C₀.structureCoeff a b e (F₀ z) • C₀.A e (F₀ z)) α β := by
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
      Setting.structure_eq,h.connection]
    refine Finset.sum_congr rfl fun e _ => ?_
    linear_combination (s a * s b * (s α * s β) * ((C₀.A a (F₀ z) e b - C₀.A b (F₀ z) e a) *
      C₀.A e (F₀ z) α β)) * h.square e
  have hC : Connection.comm (C.A a (F z)) (C.A b (F z)) α β =
      s a * s b * (s α * s β) * Connection.comm (C₀.A a (F₀ z)) (C₀.A b (F₀ z)) α β := by
    simp only [Connection.comm,Matrix.sub_apply,Matrix.mul_apply,h.connection,mul_sub,
      Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun e _ => ?_)
      (Finset.sum_congr rfl fun e _ => ?_)
    · linear_combination (s a * s b * (s α * s β) * (C₀.A a (F₀ z) α e * C₀.A b (F₀ z) e β)) *
        h.square e
    · linear_combination (s a * s b * (s α * s β) * (C₀.A b (F₀ z) α e * C₀.A a (F₀ z) e β)) *
        h.square e
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply,hD,hD,hS,hC,Matrix.add_apply,
    Matrix.sub_apply,Matrix.sub_apply]
  ring

/-- The fields of the connection and of the curvature. -/
theorem fields : Signed F₀ F (fun a => s a.2.1 * s a.2.2) (spatialField C₀) (spatialField C) ∧
    Signed F₀ F (fun a => s 0 * (s a.2.1 * s a.2.2)) (temporalField C₀) (temporalField C) ∧
    Signed F₀ F (fun a => s a.1 * (s a.2.1 * s a.2.2)) (connectionField C₀) (connectionField C) ∧
    Signed F₀ F (fun a => s a.1.1 * s a.1.2 * (s a.2.1 * s a.2.2)) (curvatureField C₀)
      (curvatureField C) ∧
    Signed F₀ F (fun _ => 1) (accelerationField C₀) (accelerationField C) ∧
    Signed F₀ F (fun _ => s 0) (secondField C₀) (secondField C) := by
  have hq (μ α β : Fin 4) : s μ * (s α * s β) * (s μ * (s α * s β)) = 1 := by
    rw [mul_mul_mul_comm,h.square,h.pair_square,one_mul]
  refine ⟨⟨fun _ => h.pair_square _ _,fun z a => ?_⟩,⟨fun _ => hq _ _ _,fun z a => ?_⟩,
    ⟨fun _ => hq _ _ _,fun z a => ?_⟩,⟨fun a => ?_,fun z a => ?_⟩,⟨fun _ => one_mul 1,
      fun z i => ?_⟩,⟨fun _ => h.square 0,fun z a => ?_⟩⟩
  · refine (h.connection a.1.succ z a.2.1 a.2.2).trans ?_
    rw [h.spatial,one_mul]
    rfl
  · refine (h.connection 0 z a.2.1 a.2.2).trans ?_
    rw [mul_assoc (s 0)]
    rfl
  · refine (h.connection a.1 z a.2.1 a.2.2).trans ?_
    rw [mul_assoc (s a.1)]
    rfl
  · rw [mul_mul_mul_comm,h.pair_square,h.pair_square,one_mul]
  · change C.F a.1.1 a.1.2 (F z) a.2.1 a.2.2 = _ * C₀.F a.1.1 a.1.2 (F₀ z) a.2.1 a.2.2
    rw [C.cartan_frame,C₀.cartan_frame]
    exact h.form C₀.smooth_A C.smooth_A h.connection _ _ z _ _
  · change C.a i (F z) = 1 * C₀.a i (F₀ z)
    rw [(FramedSlab.boost_signs C (F z) i i).1,(FramedSlab.boost_signs C₀ (F₀ z) i i).1,
      h.connection,h.spatial,h.square,one_mul]
  · change C.k a.1 a.2 (F z) = s 0 * C₀.k a.1 a.2 (F₀ z)
    rw [(FramedSlab.boost_signs C (F z) a.1 a.2).2.1,
      (FramedSlab.boost_signs C₀ (F₀ z) a.1 a.2).2.1,h.connection,h.spatial,h.spatial]
    ring

/-! ### The potential and the remainders -/

section Potential

variable {B₀ : Potential I₀ M₀} {B : Potential I M}
  (hB : ∀ l z α β, B.B l (F z) α β = s α * s β * B₀.B l (F₀ z) α β)
include hB

theorem potential : Signed F₀ F (fun a => s a.2.1 * s a.2.2) (matrices B₀.B) (matrices B.B) :=
  ⟨fun _ => h.pair_square _ _,fun z a => hB a.1 z a.2.1 a.2.2⟩

/-- The entries of the curl of a potential. -/
theorem curl : Signed F₀ F (fun a => s a.2.1 * s a.2.2) (Recovery.curl C₀ (matrices B₀.B))
    (Recovery.curl C (matrices B.B)) := by
  refine ⟨fun _ => h.pair_square _ _,fun z a => ?_⟩
  simp only [Recovery.curl,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h.spatial_derivative (f₀ := fun q => matrices B₀.B q (l,a.2))
    (f := fun q => matrices B.B q (l,a.2)) (B₀.smooth l a.2.1 a.2.2)
    (B.smooth l a.2.1 a.2.2) (fun z => hB l z a.2.1 a.2.2) m z]
  exact mul_left_comm _ _ _

/-- The remainders `E_j = A_j - (curl B)_j`. -/
theorem error :
    Signed F₀ F (fun a => s a.2.1 * s a.2.2) (curlError C₀ B₀.B) (curlError C B.B) := by
  refine ⟨fun _ => h.pair_square _ _,fun z a => ?_⟩
  rw [curlError,curlError,(h.curl hB).value,mul_sub]
  exact congrArg (· - _) (h.fields.1.value z a)

/-- The remainder `Z` of the matrix decomposition. -/
theorem remainder : Signed F₀ F (fun a => s a.1.1 * s a.1.2 * (s a.2.1 * s a.2.2))
    (remainderArray B₀ C₀) (remainderArray B C) := by
  refine ⟨fun a => by rw [mul_mul_mul_comm,h.pair_square,h.pair_square,one_mul],fun z a => ?_⟩
  have hV (a : Fin 4) (z : Z) (α β : Fin 4) : B.errorForm C a (F z) α β =
      s a * s α * s β * B₀.errorForm C₀ a (F₀ z) α β := by
    cases a using Fin.cases with
    | zero => exact h.connection 0 z α β
    | succ i =>
      rw [h.spatial,one_mul]
      have h₁ := congrFun (congrFun (matrices_error C B) (F z)) (i,α,β)
      have h₂ := congrFun (congrFun (matrices_error C₀ B₀) (F₀ z)) (i,α,β)
      exact h₁.trans (((h.error hB).value z (i,α,β)).trans (congrArg (s α * s β * ·) h₂.symm))
  have H := h.form (B₀.smooth_errorForm C₀) (B.smooth_errorForm C) hV a.1.1 a.1.2 z a.2.1 a.2.2
  change Connection.sign a.2.1 * B.Zmat C a.1.1 a.1.2 (F z) a.2.1 a.2.2 =
    _ * (Connection.sign a.2.1 * B₀.Zmat C₀ a.1.1 a.1.2 (F₀ z) a.2.1 a.2.2)
  exact (congrArg (Connection.sign a.2.1 * ·) H).trans (mul_left_comm _ _ _)

end Potential

/-- The matrices of `curl A`. -/
theorem curlA (i : Fin 3) (z : Z) (α β : Fin 4) :
    Recovery.curlA C i (F z) α β = s α * s β * Recovery.curlA C₀ i (F₀ z) α β := by
  have hB (l : Fin 3) (z : Z) (α β : Fin 4) : (spatialTriple C).B l (F z) α β =
      s α * s β * (spatialTriple C₀).B l (F₀ z) α β := h.fields.1.value z (l,α,β)
  have h₁ := congrFun (congrFun (matrices_curlA C) (F z)) (i,α,β)
  have h₂ := congrFun (congrFun (matrices_curlA C₀) (F₀ z)) (i,α,β)
  exact h₁.trans (((h.curl hB).value z (i,α,β)).trans (congrArg (s α * s β * ·) h₂.symm))

end Matched

end Curvature.LowReference.ExportTransfer
