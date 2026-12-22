import Curvature.Optical.AngularGeometry.Commutator
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Square-sum lengths of covariant tensors in a finite family of vectors

The calculus behind `st:fd114-1:contractions`. The length of a tensor in a family `e` is the
Euclidean length of the array of its values on `e`. Tensor products, contractions of two tensors
over the family and the action `J_{W,U}` are estimated slot by slot with Cauchy's inequality.
-/

open Finset
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Function (update)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type*} [Fintype κ] {r s : ℕ}

/-- The array of values of a tensor on a finite family of vectors. -/
def array (e : κ → V) (F : V [×r]→L[ℝ] ℝ) : EuclideanSpace ℝ (Fin r → κ) :=
  WithLp.toLp 2 fun a => F (e ∘ a)

/-- The square-sum length `(∑ F(e_{a₁},…,e_{a_r})²)^{1/2}`. -/
def frameLength (e : κ → V) (F : V [×r]→L[ℝ] ℝ) : ℝ := ‖array e F‖

/-- The square-sum length of a list of components. -/
def rowLength (c : κ → ℝ) : ℝ := √(∑ i, c i ^ 2)

variable (e : κ → V)

theorem frameLength_eq (F : V [×r]→L[ℝ] ℝ) : frameLength e F = √(∑ a : Fin r → κ, F (e ∘ a)^2) := by
  simp [frameLength,array,EuclideanSpace.norm_eq]

theorem frameLength_nonneg (F : V [×r]→L[ℝ] ℝ) : 0 ≤ frameLength e F := norm_nonneg _

theorem frameLength_sq (F : V [×r]→L[ℝ] ℝ) :
    frameLength e F ^ 2 = ∑ a : Fin r → κ, F (e ∘ a)^2 := by
  rw [frameLength_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem rowLength_nonneg (c : κ → ℝ) : 0 ≤ rowLength c := Real.sqrt_nonneg _

theorem rowLength_sq (c : κ → ℝ) : rowLength c ^ 2 = ∑ i, c i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem frameLength_sum {ι : Type*} (I : Finset ι) (F : ι → V [×r]→L[ℝ] ℝ) :
    frameLength e (∑ i ∈ I, F i) ≤ ∑ i ∈ I, frameLength e (F i) := by
  have h : array e (∑ i ∈ I, F i) = ∑ i ∈ I, array e (F i) := by
    ext a
    simp [array]
  rw [frameLength,h]
  exact norm_sum_le _ _

theorem frameLength_sub (F G : V [×r]→L[ℝ] ℝ) :
    frameLength e (F - G) ≤ frameLength e F + frameLength e G := by
  have h : array e (F - G) = array e F - array e G := by
    ext a
    simp [array]
  rw [frameLength,h]
  exact norm_sub_le _ _

/-- The sum over the indices of a tensor, with one slot separated. -/
theorem sum_slot (i : Fin (r+1)) (φ : (Fin (r+1) → κ) → ℝ) :
    ∑ a, φ a = ∑ x : Fin r → κ, ∑ c, φ (i.insertNth c x) := by
  rw [← (Fin.insertNthEquiv (fun _ => κ) i).sum_comp,Fintype.sum_prod_type,sum_comm]
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] in
theorem compose_insert (i : Fin (r+1)) (c : κ) (x : Fin r → κ) :
    e ∘ (i.insertNth c x : Fin (r+1) → κ) = (i.insertNth (e c) (e ∘ x) : Fin (r+1) → V) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp

/-- The square of the length, with one slot separated. -/
theorem frameLength_slot (i : Fin (r+1)) (F : V [×(r+1)]→L[ℝ] ℝ) : frameLength e F ^ 2 =
    ∑ x : Fin r → κ, ∑ c, F (i.insertNth (e c) (e ∘ x) : Fin (r+1) → V)^2 := by
  rw [frameLength_sq,sum_slot i]
  simp only [compose_insert]

/-- The sum over the indices of a product, with the two groups separated. -/
theorem sum_append (φ : (Fin (r+s) → κ) → ℝ) :
    ∑ a, φ a = ∑ x : Fin r → κ, ∑ y : Fin s → κ, φ (Fin.append x y) := by
  let E : (Fin r → κ) × (Fin s → κ) ≃ (Fin (r+s) → κ) :=
    { toFun := fun z => Fin.append z.1 z.2
      invFun := fun a => (fun i => a (Fin.castAdd s i),fun i => a (Fin.natAdd r i))
      left_inv := fun z => by simp
      right_inv := fun a => Fin.append_castAdd_natAdd }
  rw [← E.sum_comp,Fintype.sum_prod_type]
  rfl

/-- The length of a tensor product is the product of the lengths. -/
theorem frameLength_tprod (F : V [×r]→L[ℝ] ℝ) (H : V [×s]→L[ℝ] ℝ) :
    frameLength e (tprod F H) = frameLength e F * frameLength e H := by
  have h : frameLength e (tprod F H) ^ 2 = (frameLength e F * frameLength e H) ^ 2 := by
    rw [mul_pow,frameLength_sq,frameLength_sq,frameLength_sq,sum_append,sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [tprod_apply,mul_pow]
    simp [Function.comp_def]
  exact (pow_left_inj₀ (frameLength_nonneg e _)
    (mul_nonneg (frameLength_nonneg e _) (frameLength_nonneg e _)) two_ne_zero).mp h

/-- The contraction over the family of slot `i` of one tensor with slot `k` of another one. -/
def frameCross (i : Fin (r+1)) (k : Fin (s+1)) (F : V [×(r+1)]→L[ℝ] ℝ) (H : V [×(s+1)]→L[ℝ] ℝ) :
    V [×(r+s)]→L[ℝ] ℝ := ∑ c, tprod (curry V i F (e c)) (curry V k H (e c))

/-- The contraction of two tensors has length at most the product of the lengths. -/
theorem frameLength_cross (i : Fin (r+1)) (k : Fin (s+1)) (F : V [×(r+1)]→L[ℝ] ℝ)
    (H : V [×(s+1)]→L[ℝ] ℝ) :
    frameLength e (frameCross e i k F H) ≤ frameLength e F * frameLength e H := by
  refine (pow_le_pow_iff_left₀ (frameLength_nonneg e _)
    (mul_nonneg (frameLength_nonneg e _) (frameLength_nonneg e _)) two_ne_zero).mp ?_
  rw [mul_pow,frameLength_sq,frameLength_slot e i,frameLength_slot e k,sum_append,sum_mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine le_trans (le_of_eq ?_) (sum_mul_sq_le_sq_mul_sq univ
    (fun c => F (i.insertNth (e c) (e ∘ x) : Fin (r+1) → V))
    (fun c => H (k.insertNth (e c) (e ∘ y) : Fin (s+1) → V)))
  congr 1
  rw [frameCross,_root_.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [tprod_apply,curry_apply,curry_apply]
  simp [Function.comp_def]

/-- A term of the action: a covector in slot `i` times the contraction of this slot. -/
theorem frameLength_term {w : V →L[ℝ] ℝ} {u : V} {c : κ → ℝ} (hu : u = ∑ i, c i • e i)
    (i : Fin r) (F : V [×r]→L[ℝ] ℝ) {T : V [×r]→L[ℝ] ℝ}
    (hT : ∀ m, T m = w (m i) * F (update m i u)) :
    frameLength e T ≤ rowLength (fun i => w (e i)) * rowLength c * frameLength e F := by
  obtain _ | r := r
  · exact i.elim0
  refine (pow_le_pow_iff_left₀ (frameLength_nonneg e _)
    (mul_nonneg (mul_nonneg (rowLength_nonneg _) (rowLength_nonneg _))
      (frameLength_nonneg e _)) two_ne_zero).mp ?_
  have hv (x : Fin r → κ) (a : κ) : T (i.insertNth (e a) (e ∘ x) : Fin (r+1) → V) =
      w (e a) * ∑ b, c b * F (i.insertNth (e b) (e ∘ x) : Fin (r+1) → V) := by
    rw [hT,Fin.insertNth_apply_same,Fin.update_insertNth]
    change _ * curry V i F u (e ∘ x) = _
    rw [hu,map_sum,_root_.sum_apply]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [map_smul]
    rfl
  rw [mul_pow,mul_pow,rowLength_sq,rowLength_sq,frameLength_slot e i,frameLength_slot e i]
  simp only [hv,mul_pow,← sum_mul]
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq univ _ _

/-- A rank one endomorphism acting in one slot. -/
private def slotTerm (w : V →L[ℝ] ℝ) (u : V) (F : V [×r]→L[ℝ] ℝ) (i : Fin r) : V [×r]→L[ℝ] ℝ :=
  F.compContinuousLinearMap (update (fun _ => ContinuousLinearMap.id ℝ V) i (w.smulRight u))

private theorem slotTerm_apply (w : V →L[ℝ] ℝ) (u : V) (F : V [×r]→L[ℝ] ℝ) (i : Fin r)
    (m : Fin r → V) : slotTerm w u F i m = w (m i) * F (update m i u) := by
  have h : slotTerm w u F i m = F (update m i (w (m i) • u)) := by
    refine congrArg F (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h,ContinuousMultilinearMap.map_update_smul,smul_eq_mul]

/-- `|J_{W,U}F| ≤ 2r|W||U||F|` for the lengths of the components. -/
theorem frameLength_action {w U : V →L[ℝ] ℝ} {u W : V} (hu : u = ∑ c, U (e c) • e c)
    (hW : W = ∑ c, w (e c) • e c) (F : V [×r]→L[ℝ] ℝ) :
    frameLength e (action w U u W F) ≤ 2 * r * rowLength (fun c => w (e c)) *
      rowLength (fun c => U (e c)) * frameLength e F := by
  have h : action w U u W F = ∑ i, (slotTerm w u F i - slotTerm U W F i) := by
    ext m
    rw [action_apply,_root_.sum_apply]
    exact sum_congr rfl fun i _ => by rw [sub_apply,slotTerm_apply,slotTerm_apply]
  rw [h]
  refine (frameLength_sum e _ _).trans ?_
  have hi (i : Fin r) : frameLength e (slotTerm w u F i - slotTerm U W F i) ≤
      2 * (rowLength (fun c => w (e c)) * rowLength (fun c => U (e c)) * frameLength e F) := by
    refine (frameLength_sub e _ _).trans ?_
    have h₁ := frameLength_term e hu i F (slotTerm_apply w u F i)
    have h₂ := frameLength_term e hW i F (slotTerm_apply U W F i)
    linarith
  refine (sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Curvature.Optical.AngularGeometry
