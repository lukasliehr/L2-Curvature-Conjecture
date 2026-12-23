import Curvature.Coulomb.Setting.Values

/-!
# Coordinate Sobolev norms on a window

Lemma `st:fe042-1:window-norms`. The classes with the square-sum norm form the space `W r V`.
The identity on classes is a continuous linear equivalence `square` from the space with the
sum norm. Hence a curve has the same successive norm derivatives in both spaces.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex degree)
open Sobolev (L2Class HasWeakPartial MultiIndex)
open Connection.Buffer (Tuple H zero)

variable {r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

/-- The number of multi-indices of order at most `r`. -/
def count (r : ℕ) : ℕ := Nat.card {α : MultiIndex 3 // ∑ i, α i ≤ r}

theorem count_eq (r : ℕ) : count r = Fintype.card (JetIndex r) := by
  rw [count,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun α => Sobolev.mem_indices.symm)

/-- The array of `L²` classes, with the square-sum norm. -/
abbrev SquareTuple (r : ℕ) (E : Type*) [NormedAddCommGroup E] := PiLp 2 fun _ : JetIndex r => E

private def change (r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Tuple r E ≃L[ℝ] SquareTuple r E :=
  (PiLp.continuousLinearEquiv 1 ℝ fun _ : JetIndex r => E).trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : JetIndex r => E).symm

/-- The classes of `Hʳ(dx; V)` with the coordinate square-sum norm. -/
def W (r : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Submodule ℝ (SquareTuple r (L2Class 3 V)) :=
  (H r V).map ((change r (L2Class 3 V)).toLinearEquiv : _ →ₗ[ℝ] _)

/-- The identity on classes, between the two norms. -/
def square (r : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : H r V ≃L[ℝ] W r V :=
  (change r (L2Class 3 V)).submoduleMap (H r V)

namespace W

/-- Both spaces consist of the same arrays of weak partials. -/
theorem mem_iff (u : SquareTuple r (L2Class 3 V)) :
    u ∈ W r V ↔ ∀ α : JetIndex r, HasWeakPartial ⊤ α.val (u (zero r)) (u α) := by
  rw [W,Submodule.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (H.mem_iff w).mp hw
  · intro h
    exact ⟨(change r (L2Class 3 V)).symm u,(H.mem_iff _).mpr h,
      (change r (L2Class 3 V)).apply_symm_apply u⟩

def read (α : JetIndex r) : W r V →L[ℝ] L2Class 3 V :=
  (PiLp.proj 2 (fun _ : JetIndex r => L2Class 3 V) α).comp (W r V).subtypeL

def value (r : ℕ) : W r V →L[ℝ] L2Class 3 V := read (zero r)

theorem norm_eq (u : W r V) : ‖u‖ = √(∑ α, ‖read α u‖ ^ 2) := PiLp.norm_eq_of_L2 u.val

end W

theorem read_square (α : JetIndex r) (u : H r V) : W.read α (square r V u) = H.read α u := rfl

theorem value_square (u : H r V) : W.value r (square r V u) = H.value r u := rfl

/-- The two spaces coincide as sets of classes. -/
theorem same_classes (f : L2Class 3 V) :
    (∃ w : W r V, W.value r w = f) ↔ ∃ u : H r V, H.value r u = f := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(square r V).symm w,by rw [← value_square,ContinuousLinearEquiv.apply_symm_apply]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨square r V u,rfl⟩

/-- The norm of `W` is the square-sum norm of the slice setting. -/
theorem norm_square (u : H r V) : ‖square r V u‖ = squareNorm u := W.norm_eq _

/-- The comparison `w_r ≤ b_r ≤ √m_r w_r`. -/
theorem window_norms (u : H r V) :
    squareNorm u ≤ ‖u‖ ∧ ‖u‖ ≤ √(count r) * squareNorm u := by
  rw [H.norm_eq,squareNorm,count_eq]
  constructor
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : JetIndex r => (1:ℝ))
      fun α => ‖H.read α u‖
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using h

/-- The square-sum norm is also complete. -/
instance W.complete : CompleteSpace (W r V) :=
  (completeSpace_congr (e := (square r V).toEquiv) (square r V).isUniformEmbedding).mp inferInstance

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : Set ℝ} {k : ℕ∞}

theorem jet_map (L : E →L[ℝ] F) {y : ℝ → E} {u : ℕ → ℝ → E}
    (h : Time.IsJet I k y u) : Time.IsJet I k (fun t => L (y t)) fun j t => L (u j t) where
  base _ ht := congrArg L (h.base ht)
  continuous j hj := L.continuous.comp_continuousOn (h.continuous j hj)
  derivative j hj t ht := L.hasFDerivAt.comp_hasDerivWithinAt t (h.derivative j hj t ht)

/-- A linear homeomorphism preserves the lists of successive norm derivatives. -/
theorem jet_equiv (L : E ≃L[ℝ] F) {y : ℝ → E} {u : ℕ → ℝ → E} :
    Time.IsJet I k (fun t => L (y t)) (fun j t => L (u j t)) ↔ Time.IsJet I k y u := by
  refine ⟨fun h => ?_,jet_map L.toContinuousLinearMap⟩
  have hh := jet_map L.symm.toContinuousLinearMap h
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using hh

theorem jet_equiv_symm (L : E ≃L[ℝ] F) {y : ℝ → E} {u : ℕ → ℝ → F} :
    Time.IsJet I k (fun t => L (y t)) u ↔ Time.IsJet I k y fun j t => L.symm (u j t) := by
  rw [← jet_equiv L]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem curve_equiv (L : E ≃L[ℝ] F) {y : ℝ → E} (hu : UniqueDiffOn ℝ I) :
    ContDiffOn ℝ k (fun t => L (y t)) I ↔ ContDiffOn ℝ k y I := by
  rw [Time.contDiffOn_iff_jet hu,Time.contDiffOn_iff_jet hu]
  exact ⟨fun ⟨_,h⟩ => ⟨_,(jet_equiv_symm L).mp h⟩,fun ⟨_,h⟩ => ⟨_,(jet_equiv L).mpr h⟩⟩

theorem curve_equiv_derivative (L : E ≃L[ℝ] F) {y : ℝ → E} (hu : UniqueDiffOn ℝ I)
    (h : ContDiffOn ℝ ∞ y I) (j : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin j (fun t => L (y t)) I t = L (iteratedDerivWithin j y I t) := by
  obtain ⟨u,hj⟩ := (Time.contDiffOn_iff_jet (r := ⊤) hu).mp h
  rw [← hj.eq_iterated hu j le_top ht]
  exact (((jet_equiv L).mpr hj).eq_iterated hu j le_top ht).symm

end Transfer

variable {I : Set ℝ} {k : ℕ∞} {y : ℝ → H r V}

/-- The successive norm derivatives in the two norms are the same classes. -/
theorem jet_iff (u : ℕ → ℝ → H r V) :
    Time.IsJet I k (fun t => square r V (y t)) (fun j t => square r V (u j t)) ↔
      Time.IsJet I k y u := jet_equiv _

/-- Every list of derivatives for the square-sum norm comes from one for the sum norm. -/
theorem jet_symm (u : ℕ → ℝ → W r V) :
    Time.IsJet I k (fun t => square r V (y t)) u ↔
      Time.IsJet I k y fun j t => (square r V).symm (u j t) := jet_equiv_symm _

/-- Regularity of a curve on a closed interval does not depend on the norm. -/
theorem curve_iff {a b : ℝ} (hab : a < b) :
    ContDiffOn ℝ k (fun t => square r V (y t)) (Icc a b) ↔ ContDiffOn ℝ k y (Icc a b) :=
  curve_equiv _ (uniqueDiffOn_Icc hab)

/-- The successive derivatives of a smooth curve are identical. -/
theorem curve_derivative {a b : ℝ} (hab : a < b) (h : ContDiffOn ℝ ∞ y (Icc a b)) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) : iteratedDerivWithin j (fun t => square r V (y t)) (Icc a b) t =
      square r V (iteratedDerivWithin j y (Icc a b) t) :=
  curve_equiv_derivative _ (uniqueDiffOn_Icc hab) h j ht

end Curvature.Coulomb.Window
