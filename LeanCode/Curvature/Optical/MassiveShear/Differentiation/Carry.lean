import Curvature.Optical.MassiveShear.Differentiation.SheetBlock

/-!
# The fibre of the second block under a change of orthonormal frame

For `st:a19-massive-shear:differentiation`. An orthogonal matrix, of either determinant, acts on the
symmetric trace-free arrays and on the covectors by isometries. The two contractions of the block
commute with this action, so the block does not see the choice or the orientation of the frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.MassiveShear

open Massive (Covector W₂ block₂ contract₂ contract₂_apply div₂ div₂Star div₂_apply div₂Star_apply
  pair₂ stf stfProject stfProject_fixed stfProject_mem)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- An element of the fibre is determined by its entries. -/
theorem fibre_ext {c c' : W₂} (h₁ : ∀ i j, c.ofLp.1.val ![i,j] = c'.ofLp.1.val ![i,j])
    (h₂ : ∀ i, c.ofLp.2 i = c'.ofLp.2 i) : c = c' := by
  refine (WithLp.ofLp_injective 2) (Prod.ext (Subtype.ext (PiLp.ext fun w => ?_)) (PiLp.ext h₂))
  have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
  rw [hw]
  exact h₁ _ _

/-- The action of a real matrix on the fibre of the second block. -/
def carry (R : Fin 2 → Fin 2 → ℝ) (c : W₂) : W₂ := fibreOf
  (WithLp.toLp 2 fun w => ∑ a, ∑ b, (R a (w 0) * R b (w 1)) • c.ofLp.1.val ![a,b],
    WithLp.toLp 2 fun i => ∑ a, R a i • c.ofLp.2 a)

/-- A real matrix with orthonormal rows and columns. -/
structure FrameMatrix (R : Fin 2 → Fin 2 → ℝ) : Prop where
  columns : ∀ i j, ∑ a, R a i * R a j = if i = j then 1 else 0
  rows : ∀ a b, ∑ j, R a j * R b j = if a = b then 1 else 0

namespace FrameMatrix

variable {R : Fin 2 → Fin 2 → ℝ} (h : FrameMatrix R)
include h

theorem transpose : FrameMatrix fun a b => R b a := ⟨h.rows,h.columns⟩

theorem complex_rows : (R 0 0 : ℂ) * R 0 0 + R 0 1 * R 0 1 = 1 ∧
    (R 0 0 : ℂ) * R 1 0 + R 0 1 * R 1 1 = 0 ∧ (R 1 0 : ℂ) * R 1 0 + R 1 1 * R 1 1 = 1 := by
  have h₁ := h.rows 0 0
  have h₂ := h.rows 0 1
  have h₃ := h.rows 1 1
  simp only [Fin.sum_univ_two,if_true,zero_ne_one,if_false] at h₁ h₂ h₃
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩

omit h in
theorem carry_covector (c : W₂) (i : Fin 2) :
    (carry R c).ofLp.2 i = ∑ a, R a i • c.ofLp.2 a := rfl

theorem carry_tensor (c : W₂) (i j : Fin 2) : (carry R c).ofLp.1.val ![i,j] =
    ∑ a, ∑ b, (R a i * R b j) • c.ofLp.1.val ![a,b] := by
  let u : Hodge.Components ℂ 2 :=
    WithLp.toLp 2 fun w => ∑ a, ∑ b, (R a (w 0) * R b (w 1)) • c.ofLp.1.val ![a,b]
  have hu : u ∈ stf ℂ := by
    refine ⟨fun i j => ?_,?_⟩
    · change ∑ a, ∑ b, (R a i * R b j) • c.ofLp.1.val ![a,b] =
        ∑ a, ∑ b, (R a j * R b i) • c.ofLp.1.val ![a,b]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [c.ofLp.1.property.1 b a,mul_comm]
    · change ∑ i, ∑ a, ∑ b, (R a i * R b i) • c.ofLp.1.val ![a,b] = 0
      obtain ⟨h₁,h₂,h₃⟩ := h.complex_rows
      have ht := c.ofLp.1.property.2
      simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul] at ht ⊢
      linear_combination c.ofLp.1.val ![0,0] * h₁ + (c.ofLp.1.val ![0,1] + c.ofLp.1.val ![1,0]) * h₂
        + c.ofLp.1.val ![1,1] * h₃ + ht
  change stfProject ℂ u ![i,j] = _
  rw [stfProject_fixed ℂ hu]
  rfl

theorem carry_add (c d : W₂) : carry R (c + d) = carry R c + carry R d := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · change _ = (carry R c).ofLp.1.val ![i,j] + (carry R d).ofLp.1.val ![i,j]
    simp only [h.carry_tensor,← Finset.sum_add_distrib,← smul_add]
    rfl
  · change _ = (carry R c).ofLp.2 i + (carry R d).ofLp.2 i
    simp only [carry_covector,← Finset.sum_add_distrib,← smul_add]
    rfl

theorem carry_smul (k : ℂ) (c : W₂) : carry R (k • c) = k • carry R c := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · change _ = k • (carry R c).ofLp.1.val ![i,j]
    simp only [h.carry_tensor,Finset.smul_sum,smul_comm k]
    rfl
  · change _ = k • (carry R c).ofLp.2 i
    simp only [carry_covector,Finset.smul_sum,smul_comm k]
    rfl

theorem carry_sub (c d : W₂) : carry R (c - d) = carry R c - carry R d := by
  rw [sub_eq_add_neg,h.carry_add,← neg_one_smul ℂ d,h.carry_smul,neg_one_smul,← sub_eq_add_neg]

/-- The transposed matrix inverts the action. -/
theorem carry_carry (c : W₂) : carry (fun a b => R b a) (carry R c) = c := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · rw [h.transpose.carry_tensor]
    simp only [h.carry_tensor]
    have e : ∑ a, ∑ b, (R i a * R j b) • ∑ k, ∑ l, (R k a * R l b) • c.ofLp.1.val ![k,l] =
        ∑ k, ∑ l, ((∑ a, R i a * R k a) * (∑ b, R j b * R l b)) • c.ofLp.1.val ![k,l] := by
      simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
      ring
    rw [e]
    simp only [h.rows]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [carry_covector]
    have e : ∑ a, R i a • ∑ k, R k a • c.ofLp.2 k = ∑ k, (∑ a, R i a * R k a) • c.ofLp.2 k := by
      simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
      ring
    rw [e]
    simp only [h.rows,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem carry_adjoint (c d : W₂) :
    ⟪d,carry R c⟫_ℂ = ⟪carry (fun a b => R b a) d,c⟫_ℂ := by
  rw [pair₂,pair₂]
  simp only [h.carry_tensor,h.transpose.carry_tensor,carry_covector]
  simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul,map_add,map_mul,
    Complex.conj_ofReal]
  ring

theorem carry_inner (c d : W₂) : ⟪carry R d,carry R c⟫_ℂ = ⟪d,c⟫_ℂ := by
  rw [h.carry_adjoint,h.carry_carry]

/-- The action is isometric. -/
theorem carry_norm (c : W₂) : ‖carry R c‖ = ‖c‖ := by
  have h₁ := h.carry_inner c c
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h₁
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h₁)

/-- An orthogonal matrix preserves the sum of the squares of vectors. -/
theorem rotate_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (x : Fin 2 → E) :
    ‖(WithLp.toLp 2 fun i => ∑ c, R c i • x c : Gradient 2 E)‖ =
      ‖(WithLp.toLp 2 x : Gradient 2 E)‖ := by
  have h₁ : ‖(WithLp.toLp 2 fun i => ∑ c, R c i • x c : Gradient 2 E)‖^2 =
      ‖(WithLp.toLp 2 x : Gradient 2 E)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    have s (r s : ℝ) (x y : E) : RCLike.re ⟪r • x,s • y⟫_ℂ = (r * s) * (⟪x,y⟫_ℂ).re := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r x,RCLike.real_smul_eq_coe_smul (K := ℂ) s y,
        inner_smul_left,inner_smul_right,RCLike.conj_ofReal,← mul_assoc,← RCLike.ofReal_mul]
      exact Complex.re_ofReal_mul _ _
    have e (i : Fin 2) : ‖∑ c, R c i • x c‖^2 =
        ∑ a, ∑ b, (R a i * R b i) * (⟪x a,x b⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [Fin.sum_univ_two,inner_add_left,inner_add_right,map_add,s]
      ring
    simp only [e]
    have f : ∑ i, ∑ a, ∑ b, (R a i * R b i) * (⟪x a,x b⟫_ℂ).re =
        ∑ a, ∑ b, (∑ i, R a i * R b i) * (⟪x a,x b⟫_ℂ).re := by
      simp only [Fin.sum_univ_two]
      ring
    rw [f]
    simp only [h.rows,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact Finset.sum_congr rfl fun a _ => inner_self_eq_norm_sq (𝕜 := ℂ) (x a)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁

attribute [local instance] InnerProductSpace.complexToReal in
set_option backward.isDefEq.respectTransparency false in
/-- The gradients in two frames have the same norm. -/
theorem gradient_norm (g : Gradient 2 W₂) :
    ‖(WithLp.toLp 2 fun i => ∑ c, R c i • carry R (g c) : Gradient 2 W₂)‖ = ‖g‖ := by
  refine (h.rotate_norm (E := W₂) fun c => carry R (g c)).trans ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (h.carry_norm (g a))

/-- The contractions of the block commute with the change of frame. -/
theorem carry_contract (g : Gradient 2 W₂) :
    contract₂ (WithLp.toLp 2 fun i => ∑ c, R c i • carry R (g c)) = carry R (contract₂ g) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.complex_rows
  have s₁ (i a b : Fin 2) : (∑ c, R c i • carry R (g c)).ofLp.1.val ![a,b] =
      ∑ c, R c i • (carry R (g c)).ofLp.1.val ![a,b] := by
    simp only [Fin.sum_univ_two]
    rfl
  have s₂ (i a : Fin 2) : (∑ c, R c i • carry R (g c)).ofLp.2 a =
      ∑ c, R c i • (carry R (g c)).ofLp.2 a := by
    simp only [Fin.sum_univ_two]
    rfl
  refine fibre_ext (fun i j => ?_) fun j => ?_
  · rw [h.carry_tensor]
    have k₁ (g : Gradient 2 W₂) (a b : Fin 2) : (contract₂ g).ofLp.1.val ![a,b] =
        (√2 : ℝ) • (div₂Star g).val ![a,b] := rfl
    simp only [k₁,div₂Star_apply]
    change (√2 : ℝ) • -(((∑ c, R c i • carry R (g c)).ofLp.2 j +
      (∑ c, R c j • carry R (g c)).ofLp.2 i -
        (if i = j then ∑ a, (∑ c, R c a • carry R (g c)).ofLp.2 a else 0)) / 2) = _
    simp only [s₂,carry_covector]
    have t : ∑ a, ∑ c, R c a • ∑ b, R b a • (g c).ofLp.2 b = ∑ a, (g a).ofLp.2 a := by
      simp only [Fin.sum_univ_two,Complex.real_smul]
      linear_combination (g 0).ofLp.2 0 * h₁ + ((g 0).ofLp.2 1 + (g 1).ofLp.2 0) * h₂ +
        (g 1).ofLp.2 1 * h₃
    rw [t]
    have q : (∑ a, (R a i : ℂ) * R a j) = if i = j then 1 else 0 := by
      have k := congrArg Complex.ofReal (h.columns i j)
      split_ifs at k ⊢ <;> (push_cast at k; exact k)
    have q' : (if i = j then ∑ a, (g a).ofLp.2 a else 0) =
        (∑ a, (R a i : ℂ) * R a j) * ∑ a, (g a).ofLp.2 a := by
      rw [q]
      split_ifs <;> simp
    rw [q']
    simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul,if_true,zero_ne_one,
      one_ne_zero,if_false]
    ring
  · have k₂ (g : Gradient 2 W₂) (a : Fin 2) : (contract₂ g).ofLp.2 a = (√2 : ℝ) • div₂ g a := rfl
    rw [carry_covector]
    simp only [k₂,div₂_apply]
    change (√2 : ℝ) • ∑ i, (∑ c, R c i • carry R (g c)).ofLp.1.val ![i,j] = _
    simp only [s₁,h.carry_tensor]
    simp only [Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul]
    linear_combination (√2 : ℂ) * ((R 0 j * (g 0).ofLp.1.val ![0,0] +
      R 1 j * (g 0).ofLp.1.val ![0,1]) * h₁ + (R 0 j * (g 0).ofLp.1.val ![1,0] +
        R 1 j * (g 0).ofLp.1.val ![1,1] + R 0 j * (g 1).ofLp.1.val ![0,0] +
          R 1 j * (g 1).ofLp.1.val ![0,1]) * h₂ + (R 0 j * (g 1).ofLp.1.val ![1,0] +
            R 1 j * (g 1).ofLp.1.val ![1,1]) * h₃)

end FrameMatrix

end Curvature.Optical.MassiveShear
