import Curvature.Initial.Annulus.Auxiliary.Defects.Bounds
import Curvature.Parabolic.Graph.CoefficientMap.Directions

/-!
# Uniform estimates up to and outside the support

The closed annulus already includes both boundary spheres.
At every point outside it the smooth defects vanish throughout
a neighbourhood, so their ambient derivatives vanish as well.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects

open Parabolic.Graph (Field Ambient)
open Sobolev (axis directional coordinateDirections)
open Weighted (JetIndex)

variable {L : ℝ} {a : Sample L → ℝ} {f : Family L} {n : ℕ}

theorem finite_uniform {ι : Type*} [Fintype ι] {u : ι → Sample L → Ambient → ℝ}
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, |u i D x| ≤ C * D.ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x i, |u i D x| ≤ C * D.ε := by
  choose C hC hc using h
  exact ⟨∑ i, C i,Finset.sum_nonneg fun _ _ => hC _,fun D x i =>
    (hc i D x).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)) D.pos)⟩

theorem zero_off (D : Sample L) {x : Ambient} (hx : x ∉ shell) :
    E D.g D.k =ᶠ[𝓝 x] 0 ∧ J D.g D.k =ᶠ[𝓝 x] 0 := by
  have hc : IsClosed shell :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have he (y : Ambient) (hy : y ∉ shell) := D.vanish y
    (show ‖y‖ ≤ 3/4 ∨ 1 ≤ ‖y‖ from by
      by_cases hh : ‖y‖ ≤ 3/4
      · exact Or.inl hh
      exact Or.inr (le_of_not_gt fun h => hy ⟨(lt_of_not_ge hh).le,h.le⟩))
  exact ⟨(hc.isOpen_compl.eventually_mem hx).mono fun y hy => (he y hy).1,
    (hc.isOpen_compl.eventually_mem hx).mono fun y hy => (he y hy).2⟩

theorem global (hf : Value Sample.ε f)
    (hz : ∀ (D : Sample L) x, x ∉ shell → f D x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, |f D x| ≤ C * D.ε := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  refine ⟨C,hC,fun D x => ?_⟩
  by_cases hx : x ∈ shell
  · exact hc D x hx
  rw [hz D x hx,abs_zero]
  exact mul_nonneg hC D.pos

theorem first_global (hf : Small f 1)
    (hz : ∀ (D : Sample L) x, x ∉ shell → f D =ᶠ[𝓝 x] 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, |f D x| ≤ C * D.ε ∧
      ∀ i, |fderiv ℝ (f D) x (axis i)| ≤ C * D.ε := by
  obtain ⟨A,hA,ha⟩ := global hf.value (fun D x hx => (hz D x hx).eq_of_nhds)
  have hd (i : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, |diff i f D x| ≤ C * D.ε := by
    refine global (hf.deriv i).value (fun D x hx => ?_)
    change fderiv ℝ (f D) x (axis i) = 0
    rw [(hz D x hx).fderiv_eq]
    simp
  obtain ⟨B,hB,hb⟩ := finite_uniform (u := fun i => diff i f) hd
  refine ⟨A+B,add_nonneg hA hB,fun D x => ?_⟩
  rw [add_mul]
  exact ⟨(ha D x).trans (le_add_of_nonneg_right (mul_nonneg hB D.pos)),
    fun i => (hb D x i).trans (le_add_of_nonneg_left (mul_nonneg hA D.pos))⟩

theorem norm_vector {v : Ambient} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ 3*B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3, B^2) (Finset.sum_le_sum fun i _ => ?_) ?_
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · simp
    nlinarith [sq_nonneg B]

theorem cNorm_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : Ambient → V} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖u x‖ ≤ B ∧ ∀ i, ‖fderiv ℝ u x (axis i)‖ ≤ B) :
    cNorm univ 1 u ≤ ENNReal.ofReal (Fintype.card (JetIndex 1) * B) := by
  have he : (Fintype.card (JetIndex 1) : ℝ)*B = ∑ _ : JetIndex 1, B := by simp
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB)]
  refine Finset.sum_le_sum fun α _ => iSup₂_le fun x _ => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hl : (coordinateDirections α.val).length ≤ 1 := by
    rw [Sobolev.coordinateDirections_length]
    exact Sobolev.mem_indices.mp α.property
  unfold Extension.Classical.classicalPartial
  generalize heq : coordinateDirections α.val = l at hl ⊢
  cases l with
  | nil => exact (h x).1
  | cons v l =>
    have hv : v ∈ coordinateDirections α.val := heq.symm ▸ List.mem_cons_self
    obtain ⟨i,rfl⟩ := Parabolic.Graph.Coefficient.direction_is_axis α.val hv
    have hz : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hl))
    rw [hz]
    exact (h x).2 i

end Curvature.Initial.Annulus.Auxiliary.Defects
