import Curvature.Calculus.MatrixBounds
import Curvature.Einstein.Basic
import Curvature.Optical.Partition.Bilinear
import Curvature.Optical.Partition.Blocks
import Curvature.Optical.JetProducts
import Curvature.Analysis.MixedProduct.Indices

/-!
# Weighted derivatives of an inverse matrix

Lemma 70.12 (`st:fd094-1:inverse-jets`). The matrix array norm is
Frobenius. The hypothesis on the value of the inverse uses the
Euclidean operator norm. Labelling each derivative slot separately
retains all binomial multiplicities even for repeated directions.
-/

open Filter Set
open scoped ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.InverseJets

open Einstein (Mat)
open Optical.Partition (D D_empty D_enum label injective_label mem_label)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d p q : ℕ} {B : E → Mat d} {U : Set E} {x : E} {H T L : ℝ}

/-- The smooth locus only requires the determinant condition. In particular
the set on which the uniform estimates hold need not be open. -/
theorem smooth (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) :
    IsOpen {y | y ∈ U ∧ (B y).det ≠ 0} ∧
    ContDiffOn ℝ ∞ (fun y => (B y)⁻¹) {y | y ∈ U ∧ (B y).det ≠ 0} := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, MatrixBounds.smooth_inverse
    (hb.mono fun _ hy => hy.1) fun _ hy => hy.2⟩
  intro y hy
  have hn := ho.mem_nhds hy.1
  exact inter_mem hn ((hb.continuousOn.continuousAt hn).preimage_mem_nhds
    ((isOpen_det_ne_zero (Fin d)).mem_nhds hy.2))

/-- A bound for all orders up to the final argument. -/
def C (d : ℕ) (T H : ℝ) : ℕ → ℝ
  | 0 => max 1 (√(d : ℝ) * T)
  | q+1 => max (C d T H q) (T * (2^(q+1) * (H * C d T H q)))

theorem one_le (d : ℕ) (T H : ℝ) (q : ℕ) : 1 ≤ C d T H q := by
  induction q with
  | zero => exact le_max_left _ _
  | succ q ih => exact ih.trans (le_max_left _ _)

section Labelled

variable [DecidableEq ι] {I : Finset ι}

/-- The empty subset in the product rule is the only term involving
the full inverse derivative. -/
theorem recursion (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hi : ∀ y ∈ U, (B y).det ≠ 0) (hx : x ∈ U) (hn : I.Nonempty) (v : ι → E) :
    D I v (fun y => (B y)⁻¹) x =
      -((B x)⁻¹ * ∑ S ∈ I.powerset.erase ∅,
        D S v B x * D (I \ S) v (fun y => (B y)⁻¹) x) := by
  have ha := MatrixBounds.smooth_inverse hb hi
  have he : (fun y => B y * (B y)⁻¹) =ᶠ[𝓝 x] fun _ => 1 :=
    (ho.eventually_mem hx).mono fun y hy =>
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hi y hy))
  have hz := (he.iteratedFDeriv (𝕜 := ℝ) I.card).eq_of_nhds
  rw [iteratedFDeriv_const_of_ne (Finset.card_pos.mpr hn).ne', Pi.zero_apply] at hz
  have hp := Optical.Partition.bilinear ho hb ha (ContinuousLinearMap.mul ℝ (Mat d)) I v hx
  change D I v (fun y => B y * (B y)⁻¹) x =
    ∑ S ∈ I.powerset, D S v B x * D (I \ S) v (fun y => (B y)⁻¹) x at hp
  rw [D_enum ho (hb.mul ha) hx _ _ (label I) (injective_label I) (mem_label I), hz,
    _root_.zero_apply, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset I),
    D_empty, Finset.sdiff_empty] at hp
  rw [eq_neg_of_add_eq_zero_left hp.symm, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hi x hx)), Matrix.one_mul]

/-- Each slot can carry its own nonnegative weight. All subset bounds
are only needed at the point of evaluation. -/
theorem labelled (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hi : ∀ y ∈ U, (B y).det ≠ 0) (hx : x ∈ U)
    (ht : ‖euclideanOperator ((B x)⁻¹)‖ ≤ T) (hh : 0 ≤ H)
    (v : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : I.card ≤ q)
    (h : ∀ S ⊆ I, S.Nonempty → ‖D S v B x‖ ≤ H * ∏ i ∈ S, w i) :
    ‖D I v (fun y => (B y)⁻¹) x‖ ≤ C d T H q * ∏ i ∈ I, w i := by
  have ht' := (norm_nonneg _).trans ht
  have hw' (S : Finset ι) : 0 ≤ ∏ i ∈ S, w i := Finset.prod_nonneg fun i _ => hw i
  induction q generalizing I with
  | zero =>
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hq), D_empty, Finset.prod_empty, mul_one]
    exact (MatrixBounds.frobenius_le _).trans
      ((mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans (le_max_right _ _))
  | succ q ih =>
    rw [C]
    by_cases hle : I.card ≤ q
    · exact (ih hle h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw' I))
    have he : I.card = q+1 := by omega
    have hc := zero_le_one.trans (one_le d T H q)
    have hterm (S : Finset ι) (hs : S ∈ I.powerset.erase ∅) :
        ‖D S v B x * D (I \ S) v (fun y => (B y)⁻¹) x‖ ≤
          H * C d T H q * ∏ i ∈ I, w i := by
      obtain ⟨hne,hs'⟩ := Finset.mem_erase.mp hs
      have hsi := Finset.mem_powerset.mp hs'
      have hn := Finset.nonempty_iff_ne_empty.mpr hne
      have hsmall : (I \ S).card ≤ q := by
        rw [Finset.card_sdiff_of_subset hsi]
        have := Finset.card_pos.mpr hn
        omega
      refine (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul (h S hsi hn) (ih hsmall fun A ha =>
          h A (ha.trans Finset.sdiff_subset)) (norm_nonneg _) (mul_nonneg hh (hw' S))).trans_eq ?_)
      rw [mul_mul_mul_comm, mul_comm (∏ i ∈ S, w i), Finset.prod_sdiff hsi]
    have hnum : ((I.powerset.erase ∅).card : ℝ) ≤ 2^(q+1) := by
      have hn := Finset.card_le_card (Finset.erase_subset (∅ : Finset ι) I.powerset)
      rw [Finset.card_powerset,he] at hn
      exact_mod_cast hn
    rw [recursion ho hb hi hx (Finset.card_pos.mp (by omega)) v, norm_neg]
    refine (MatrixBounds.frobenius_mul _ _).trans
      ((mul_le_mul ht ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
        (norm_nonneg _) ht').trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum
      (mul_nonneg (mul_nonneg hh hc) (hw' I))) ht').trans ?_
    rw [← mul_assoc (2^(q+1) : ℝ), ← mul_assoc T]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hw' I)

end Labelled

private theorem prod_label (S : Finset ι) (w : ι → ℝ) :
    ∏ j, w (label S j) = ∏ i ∈ S, w i := by
  refine Finset.prod_bij (fun j _ => label S j)
    (fun j _ => Optical.Partition.label_mem S j)
    (fun _ _ _ _ h => injective_label S h) ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨j,hj⟩ := (mem_label S i).mp hi
  exact ⟨j, Finset.mem_univ _, hj⟩

/-- A tuple of directions with a weight per direction, also allowing
repetitions. Only the value at `x` needs to be invertible. -/
theorem directions (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hx : x ∈ U) (hi : (B x).det ≠ 0)
    (ht : ‖euclideanOperator ((B x)⁻¹)‖ ≤ T) (hh : 0 ≤ H)
    (v : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ n : ℕ, 0 < n → n ≤ q → ∀ j : Fin n → ι,
      ‖iteratedFDeriv ℝ n B x (v ∘ j)‖ ≤ H * ∏ i, w (j i))
    {k : ℕ} (hk : k ≤ q) (j : Fin k → ι) :
    ‖iteratedFDeriv ℝ k (fun y => (B y)⁻¹) x (v ∘ j)‖ ≤ C d T H q * ∏ i, w (j i) := by
  obtain ⟨ho',ha⟩ := smooth ho hb
  have hx' : x ∈ {y | y ∈ U ∧ (B y).det ≠ 0} := ⟨hx,hi⟩
  rw [← Function.comp_id (v ∘ j), ← D_enum ho' ha hx' Finset.univ (v ∘ j) id
    Function.injective_id (by simp)]
  refine labelled ho' (hb.mono fun _ hy => hy.1) (fun _ hy => hy.2) hx' ht hh
    (v ∘ j) (w ∘ j) (fun i => hw (j i)) (by simpa) ?_
  intro S _ hs
  have hsq := (Finset.card_le_univ S).trans (by simpa using hk : Fintype.card (Fin k) ≤ q)
  rw [D_enum ho hb hx _ _ (label S) (injective_label S) (mem_label S), ← prod_label]
  exact h _ (Finset.card_pos.mpr hs) hsq (j ∘ label S)

/-- Full multilinear operator norms, with an arbitrary length scale. -/
theorem operator_le (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hx : x ∈ U) (hi : (B x).det ≠ 0)
    (ht : ‖euclideanOperator ((B x)⁻¹)‖ ≤ T) (hl : 0 < L) (hh : 0 ≤ H)
    (h : ∀ n : ℕ, 0 < n → n ≤ q → ‖iteratedFDeriv ℝ n B x‖ ≤ H * L⁻¹ ^ n)
    {k : ℕ} (hk : k ≤ q) :
    ‖iteratedFDeriv ℝ k (fun y => (B y)⁻¹) x‖ ≤ C d T H q * L⁻¹ ^ k := by
  have hc := zero_le_one.trans (one_le d T H q)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hw (n : ℕ) (hn : 0 < n) (hnq : n ≤ q) (j : Fin n → E) :
      ‖iteratedFDeriv ℝ n B x (id ∘ j)‖ ≤ H * ∏ i, (L⁻¹ * ‖j i‖) := by
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Function.id_comp,mul_assoc] using ContinuousMultilinearMap.le_of_opNorm_le (h n hn hnq) j
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Function.id_comp,mul_assoc] using directions ho hb hx hi ht hh id (fun e => L⁻¹ * ‖e‖)
      (fun _ => by positivity) hw hk v

/-- The order-zero input is the inverse bound. The positive derivative
hypothesis places no restriction on the size of `B x` itself. -/
theorem jet_le (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hx : x ∈ U) (hi : (B x).det ≠ 0)
    (ht : ‖euclideanOperator ((B x)⁻¹)‖ ≤ T) (hh : 0 ≤ H)
    (h : ∀ n : ℕ, 0 < n → n ≤ q → ‖iteratedFDeriv ℝ n B x‖ ≤ H) :
    Optical.JetProducts.jet q (fun y => (B y)⁻¹) x ≤ C d T H q := by
  refine Optical.JetProducts.jet_le fun k hk => ?_
  simpa using operator_le ho hb hx hi ht one_pos hh (by simpa using h) hk

section Cartesian

open Sobolev (Domain MultiIndex axis directional coordinateDirections multiplicity)

variable {U J : Set (Domain p)} {B : Domain p → Mat d} {x : Domain p}

private theorem coordinates (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hx : x ∈ U) {n : ℕ} (j : Fin n → Fin p) :
    iteratedFDeriv ℝ n B x (axis ∘ j) =
      directional (coordinateDirections (multiplicity (List.ofFn j))) B x := by
  have hd : ContDiffOn ℝ n B U := hb.of_le (Graph.JetBound.finite n)
  have he := Sobolev.directional_eq_iteratedFDeriv ho hd le_rfl (axis ∘ j) hx
  dsimp only at he
  rw [← he, ← List.map_ofFn]
  exact Sobolev.directional_perm ho hd (by simp)
    (Sobolev.coordinateDirections_perm (List.ofFn j)) hx

/-- Lemma 70.12 (`st:fd094-1:inverse-jets`), Cartesian multi-index form.
The same constant works for arbitrary open domains, comparison sets,
scales and coefficient fields. See `smooth` for the whole open locus. -/
theorem weighted (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hj : J ⊆ U) (hi : ∀ x ∈ J, (B x).det ≠ 0)
    (ht : ∀ x ∈ J, ‖euclideanOperator ((B x)⁻¹)‖ ≤ T) (hl : 0 < L) (hh : 0 ≤ H)
    (h : ∀ x ∈ J, ∀ α : MultiIndex p, 0 < ∑ i, α i → (∑ i, α i) ≤ q →
      ‖directional (coordinateDirections α) B x‖ ≤ H * L⁻¹ ^ (∑ i, α i)) :
    ∀ x ∈ J, ∀ α : MultiIndex p, (∑ i, α i) ≤ q →
      ‖directional (coordinateDirections α) (fun y => (B y)⁻¹) x‖ ≤
        C d T H q * L⁻¹ ^ (∑ i, α i) := by
  intro x hx α hα
  have hd (n : ℕ) (hn : 0 < n) (hnq : n ≤ q) (j : Fin n → Fin p) :
      ‖iteratedFDeriv ℝ n B x (axis ∘ j)‖ ≤ H * ∏ _i : Fin n, L⁻¹ := by
    have he : (∑ i, multiplicity (List.ofFn j) i) = n := by
      simpa using (Sobolev.coordinateDirections_perm (List.ofFn j)).length_eq.symm
    rw [coordinates ho hb (hj hx) j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa only [he] using h x hx (multiplicity (List.ofFn j)) (he.symm ▸ hn) (he.symm ▸ hnq)
  have hw : (Mixed.word α).length = ∑ i, α i := by
    simpa using (Sobolev.coordinateDirections_perm (Mixed.word α)).length_eq
  have hd' := directions ho hb (hj hx) (hi x hx) (ht x hx) hh axis (fun _ => L⁻¹)
    (fun _ => by positivity) hd (hw.trans_le hα) (Mixed.word α).get
  obtain ⟨ho',ha⟩ := smooth ho hb
  rw [coordinates ho' ha ⟨hj hx, hi x hx⟩, List.ofFn_get, Mixed.multiplicity_word,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw] at hd'
  exact hd'

end Cartesian

end Curvature.Exterior.InverseJets
