import Curvature.Geometry.RicciFrames
import Curvature.LinearAlgebra.Diagonal

/-!
# Square-sum norms by contraction

The screen norms in Definition `st:fd119-1:phase`. The norm of a covector or of a bilinear form
is a contraction with the inverse of the metric. This is defined at every point and
depends continuously on the coefficients. In every orthonormal basis it is the root of
the sum of the squared entries. If the slots vanish on a unit vector V, only the entries on an
orthonormal basis of `V^⊥` remain.
-/

open Module
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.NormalizedPhase

open Chart (Form Lin)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm of a covector dual to the metric h. -/
def covectorNorm (h : Form X) (α : Lin X ℝ) : ℝ := √(α (h.inverse α))

/-- The full contraction norm of a bilinear form in the metric h. -/
def formNorm [FiniteDimensional ℝ X] (h F : Form X) : ℝ :=
  √(Chart.traceL (h.inverse.comp (h.bilinearComp (h.inverse.comp F) (h.inverse.comp F))))

theorem covectorNorm_nonneg (h : Form X) (α : Lin X ℝ) : 0 ≤ covectorNorm h α := Real.sqrt_nonneg _

theorem formNorm_nonneg [FiniteDimensional ℝ X] (h F : Form X) : 0 ≤ formNorm h F :=
  Real.sqrt_nonneg _

section Frame

variable {h F : Form X} {α : Lin X ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Basis ι ℝ X}
    (he : ∀ i k, h (e i) (e k) = if i = k then 1 else 0)
include he

theorem repr_eq (v : X) (i : ι) : e.repr v i = h v (e i) := by
  conv_rhs => rw [← e.sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem pair_expansion (v w : X) : h v w = ∑ i, h v (e i) * h w (e i) := by
  conv_lhs => rw [← e.sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,repr_eq he]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem value_expansion (α : Lin X ℝ) (v : X) : α v = ∑ i, h v (e i) * α (e i) := by
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,repr_eq he]

variable (hi : h.IsInvertible)
include hi

theorem covector_contraction (α : Lin X ℝ) : α (h.inverse α) = ∑ i, α (e i)^2 := by
  rw [value_expansion he]
  simp only [hi.self_apply_inverse,sq]

theorem form_contraction [FiniteDimensional ℝ X] (F : Form X) :
    Chart.traceL (h.inverse.comp (h.bilinearComp (h.inverse.comp F) (h.inverse.comp F))) =
      ∑ i, ∑ k, F (e i) (e k)^2 := by
  rw [Chart.traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq he,← covector_contraction he hi]
  change h (h.inverse _) (e i) = _
  rw [hi.self_apply_inverse]
  change h (h.inverse (F (e i))) (h.inverse (F (e i))) = _
  rw [hi.self_apply_inverse]

/-- The dual norm is the square sum of the entries. -/
theorem covectorNorm_sq (α : Lin X ℝ) : covectorNorm h α^2 = ∑ i, α (e i)^2 := by
  rw [covectorNorm,Real.sq_sqrt,covector_contraction he hi]
  rw [covector_contraction he hi]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem formNorm_sq [FiniteDimensional ℝ X] (F : Form X) :
    formNorm h F^2 = ∑ i, ∑ k, F (e i) (e k)^2 := by
  rw [formNorm,Real.sq_sqrt,form_contraction he hi]
  rw [form_contraction he hi]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Frame

section Bounds

variable [FiniteDimensional ℝ X] {h : Form X} (hi : h.IsInvertible)
    (hs : ∀ v w, h v w = h w v) (hp : ∀ v, v ≠ 0 → 0 < h v v)
include hi hs hp

theorem covector_le (α : Lin X ℝ) (v : X) : |α v| ≤ covectorNorm h α * √(h v v) := by
  obtain ⟨e,he⟩ := exists_ortho_frame (B := h.toBilinForm) hs hp rfl
  have he' : ∀ i k, h (e i) (e k) = if i = k then 1 else 0 := he
  have hv : 0 ≤ h v v := by
    rw [pair_expansion he']
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (covectorNorm_nonneg _ _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hv,covectorNorm_sq he' hi,value_expansion he' α v,
    pair_expansion he' v v]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [mul_comm]
  simp only [sq]

/-- The dual norm is attained, so that it is the least constant in `covector_le`. -/
theorem covector_attained (α : Lin X ℝ) :
    α (h.inverse α) = covectorNorm h α * √(h (h.inverse α) (h.inverse α)) := by
  obtain ⟨e,he⟩ := exists_ortho_frame (B := h.toBilinForm) hs hp rfl
  have he' : ∀ i k, h (e i) (e k) = if i = k then 1 else 0 := he
  rw [hi.self_apply_inverse,covectorNorm,Real.mul_self_sqrt]
  rw [covector_contraction he' hi]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem form_le (F : Form X) (v w : X) : |F v w| ≤ formNorm h F * √(h v v) * √(h w w) := by
  obtain ⟨e,he⟩ := exists_ortho_frame (B := h.toBilinForm) hs hp rfl
  have he' : ∀ i k, h (e i) (e k) = if i = k then 1 else 0 := he
  have hv : 0 ≤ h v v := by
    rw [pair_expansion he']
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine (covector_le hi hs hp (F v) w).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine le_of_sq_le_sq ?_ (mul_nonneg (formNorm_nonneg _ _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hv,covectorNorm_sq he' hi,formNorm_sq he' hi,Finset.sum_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hF : F v (e k) = ∑ i, h v (e i) * F (e i) (e k) := value_expansion he' (F.flip (e k)) v
  rw [hF,pair_expansion he' v v]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [mul_comm]
  simp only [sq]

end Bounds

section Screen

variable [FiniteDimensional ℝ X] {h : Form X} (hi : h.IsInvertible)
    (hs : ∀ v w, h v w = h w v) (hd : finrank ℝ X = 3) {V : X} (hV : h V V = 1)
    {e : Fin 2 → X} (h0 : ∀ i, h V (e i) = 0)
    (he : ∀ i k, h (e i) (e k) = if i = k then 1 else 0)
include hs hd hV h0 he

omit [FiniteDimensional ℝ X] in
/-- A screen basis with V appended is an orthonormal basis of the slice. -/
theorem append_unit : ∃ f : Basis (Fin 3) ℝ X, f 0 = V ∧ (∀ i : Fin 2, f i.succ = e i) ∧
    ∀ i k, h (f i) (f k) = if i = k then 1 else 0 := by
  let v : Fin 3 → X := Fin.cons V e
  have ho : ∀ i k, h (v i) (v k) = if i = k then 1 else 0 := by
    intro i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
    · simpa [v] using hV
    · simpa [v,(Fin.succ_ne_zero k).symm] using h0 k
    · simpa [v,Fin.succ_ne_zero i] using (hs _ _).trans (h0 i)
    · simpa [v,Fin.succ_inj] using he i k
  have hl : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
    have hk := congrArg (fun x => h x (v k)) hc
    simpa [ho] using hk
  let f := basisOfLinearIndependentOfCardEqFinrank hl (by simp [hd])
  have hf : ⇑f = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨f,by rw [hf]; rfl,fun i => by rw [hf]; rfl,fun i k => by rw [hf]; exact ho i k⟩

include hi

omit [FiniteDimensional ℝ X] in
/-- For a covector vanishing on V, only the screen entries contribute. -/
theorem covectorNorm_screen {α : Lin X ℝ} (hα : α V = 0) :
    covectorNorm h α^2 = ∑ i, α (e i)^2 := by
  obtain ⟨f,h₁,h₂,h₃⟩ := append_unit hs hd hV h0 he
  rw [covectorNorm_sq h₃ hi,Fin.sum_univ_succ,h₁,hα]
  simp [h₂]

theorem formNorm_screen {F : Form X} (hl : ∀ v, F V v = 0) (hr : ∀ v, F v V = 0) :
    formNorm h F^2 = ∑ i, ∑ k, F (e i) (e k)^2 := by
  obtain ⟨f,h₁,h₂,h₃⟩ := append_unit hs hd hV h0 he
  rw [formNorm_sq h₃ hi,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 2),h₁,h₂,hl,hr]
  simp

end Screen

end Curvature.Optical.NormalizedPhase
