import Curvature.Extension.Ball.Matching
import Curvature.Extension.Ball.Comparison
import Curvature.Calculus.Composition
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Pointwise derivative estimates for one reflected term

The cutoff and the data are evaluated on the product of the radial
parameter and space. This puts all dependence on the dilation in a
single inner map. Every derivative of that map has at most linear
growth in the dilation on the fixed annulus.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {δ B : ℝ} {x : X}

def jetLength (m : ℕ) (g : X → E) (x : X) : ℝ :=
  Real.sqrt (∑ α : Weighted.JetIndex m, ‖Sobolev.directional
    (Sobolev.coordinateDirections α.val) g x‖ ^ 2)

theorem jetLength_nonneg (m : ℕ) (g : X → E) (x : X) : 0 ≤ jetLength m g x :=
  Real.sqrt_nonneg _

private theorem finite_bound (m : ℕ) (C : ℕ → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ m, C i ≤ D := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.range (m+1)) C
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨max 1 (C i), le_max_left _ _, fun j hj =>
    (hi j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))).trans (le_max_right _ _)⟩

private theorem projection_bound {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : U →L[ℝ] V} (hp : ‖P‖ ≤ 1) {f : V → E}
    (hf : ContDiff ℝ ∞ f) (i : ℕ) (p : U) :
    ‖iteratedFDeriv ℝ i (f ∘ P) p‖ ≤ ‖iteratedFDeriv ℝ i f (P p)‖ := by
  rw [P.iteratedFDeriv_comp_right hf p (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hp))

def cutData (δ : ℝ) (g : X → E) (p : ℝ × X) : E := cutoff δ p.1 • g p.2

theorem smooth_cutData (δ : ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (cutData δ g) :=
  ((cutoff_smooth δ).comp contDiff_fst).smul (hg.comp contDiff_snd)

private theorem cutData_bound (hd : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g : X → V), ContDiff ℝ ∞ g → ∀ i ≤ m, ∀ p : ℝ × X,
      ‖iteratedFDeriv ℝ i (cutData δ g) p‖ ≤ C * jetLength m g p.2 := by
  choose D hD hD' using cutoff_derivative_bound hd
  obtain ⟨L, hL, hL'⟩ := finite_bound m D
  refine ⟨2 ^ m * L * 3 ^ m, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL)
      (one_le_pow₀ (by norm_num)), fun {V} _ _ g hg i hi p => ?_⟩
  let P := ContinuousLinearMap.fst ℝ ℝ X
  let Q := ContinuousLinearMap.snd ℝ ℝ X
  have hc := (cutoff_smooth δ).comp P.contDiff
  have hg' := hg.comp Q.contDiff
  apply (norm_iteratedFDeriv_smul_le hc hg' p
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).trans
  have hJ : 0 ≤ jetLength m g p.2 := jetLength_nonneg _ _ _
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * L * (3 ^ m * jetLength m g p.2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hji := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h₁ := projection_bound (ContinuousLinearMap.norm_fst_le ℝ ℝ X) (cutoff_smooth δ) j p
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h₁
      have h₂ := projection_bound (ContinuousLinearMap.norm_snd_le ℝ ℝ X) hg (i-j) p
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁.trans
        ((hD' j p.1).trans (hL' _ (hji.trans hi)))) (by positivity))
        (h₂.trans (iteratedFDeriv_le_coordinate m ((Nat.sub_le _ _).trans hi) hg.contDiffAt))
        (norm_nonneg _) (by have := zero_le_one.trans hL; positivity)
    _ = (2 : ℝ) ^ i * L * (3 ^ m * jetLength m g p.2) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ (2 : ℝ) ^ m * L * (3 ^ m * jetLength m g p.2) := by
      have := zero_le_one.trans hL
      gcongr
      norm_num
    _ = _ := by ring

def collarBase (x : X) : ℝ × X := (0, direction x)

def collarSlope (x : X) : ℝ × X := (1 - ‖x‖, (1 - ‖x‖) • direction x)

def collarMap (B : ℝ) : X → ℝ × X := collarBase + B • collarSlope

theorem collarMap_apply (B : ℝ) (x : X) :
    collarMap B x = (-B * (‖x‖ - 1), (1 - B * (‖x‖ - 1)) • direction x) := by
  change (0 + B * (1 - ‖x‖), direction x + B • (1 - ‖x‖) • direction x) = _
  rw [smul_smul, show 1 - B * (‖x‖ - 1) = 1 + B * (1 - ‖x‖) by ring, add_smul, one_smul,
    show 0 + B * (1 - ‖x‖) = -B * (‖x‖ - 1) by ring]

private theorem smooth_base (hx : x ≠ 0) : ContDiffAt ℝ ∞ collarBase x :=
  contDiffAt_const.prodMk (smooth_direction hx)

private theorem smooth_slope (hx : x ≠ 0) : ContDiffAt ℝ ∞ collarSlope x := by
  have h : ContDiffAt ℝ ∞ (fun x : X => 1 - ‖x‖) x :=
    contDiffAt_const.sub (contDiffAt_id.norm ℝ hx)
  exact h.prodMk (h.smul (smooth_direction hx))

theorem smooth_collarMap (hx : x ≠ 0) (B : ℝ) : ContDiffAt ℝ ∞ (collarMap B) x :=
  (smooth_base hx).add ((smooth_slope hx).const_smul B)

def annulus : Set X := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4}

theorem annulus_compact : IsCompact annulus := by
  apply (isCompact_closedBall (0 : X) (5 / 4)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem annulus_ne (hx : x ∈ annulus) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hx.1)

private theorem annulus_bound (m : ℕ) {P : X → ℝ × X}
    (hP : ∀ {x : X}, x ≠ 0 → ContDiffAt ℝ ∞ P x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ x ∈ annulus, ‖iteratedFDeriv ℝ i P x‖ ≤ C := by
  choose D hD using fun i => annulus_compact.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ i P) (fun _ hx => ((hP (annulus_ne hx)).continuousAt_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).continuousWithinAt)
  obtain ⟨L, hL, hL'⟩ := finite_bound m D
  exact ⟨L, hL, fun i hi x hx => (hD i x hx).trans (hL' i hi)⟩

theorem collarMap_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 1 ≤ B → ∀ i ≤ m, ∀ x ∈ annulus,
      ‖iteratedFDeriv ℝ i (collarMap B) x‖ ≤ C * B := by
  obtain ⟨C, hC, hC'⟩ := annulus_bound m smooth_base
  obtain ⟨D, hD, hD'⟩ := annulus_bound m smooth_slope
  refine ⟨C + D, by linarith, fun B hB i hi x hx => ?_⟩
  have h := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
  have hp := (smooth_slope (annulus_ne hx)).of_le h
  rw [collarMap, iteratedFDeriv_add_apply (g := B • collarSlope) ((smooth_base (annulus_ne hx)).of_le h)
    (hp.const_smul B), iteratedFDeriv_const_smul_apply hp, add_mul, mul_comm D B]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hB)]
  exact add_le_add ((hC' i hi x hx).trans (le_mul_of_one_le_right (zero_le_one.trans hC) hB))
    (mul_le_mul_of_nonneg_left (hD' i hi x hx) (zero_le_one.trans hB))

def collarTerm (δ B : ℝ) (g : X → E) : X → E := cutData δ g ∘ collarMap B

theorem smooth_collarTerm (δ B : ℝ) (hg : ContDiff ℝ ∞ g) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (collarTerm δ B g) x :=
  (smooth_cutData δ hg).contDiffAt.comp x (smooth_collarMap hx B)

theorem collarTerm_eq (δ B : ℝ) (g : X → E) (x : X) :
    collarTerm δ B g x = profile δ g (direction x) (-B * (‖x‖ - 1)) := by
  simp [collarTerm, collarMap_apply, cutData, profile, radial, sub_eq_add_neg]


theorem collarTerm_bound (hd : 0 < δ) (m : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g : X → V), ContDiff ℝ ∞ g → ∀ B : ℝ, 1 ≤ B → ∀ i ≤ m, ∀ x ∈ annulus,
      ‖iteratedFDeriv ℝ i (collarTerm δ B g) x‖ ≤ L * B ^ m *
        jetLength m g ((1 - B * (‖x‖ - 1)) • direction x) := by
  obtain ⟨C, hC, hC'⟩ := collarMap_bound m
  obtain ⟨D, hD, hD'⟩ := cutData_bound.{u} hd m
  obtain ⟨L, hL, hL'⟩ := finite_bound m
    (fun i => (Fintype.card (OrderedFinpartition i) : ℝ) * C ^ i * D)
  refine ⟨L, hL, fun {V} _ _ g hg B hB i hi x hx => ?_⟩
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h₀ := jetLength_nonneg m g (collarMap B x).2
  have h := Calculus.chain_scale_bound (f := cutData δ g) (g := collarMap B)
    (x := x) (m := i) ((smooth_cutData δ hg).contDiffAt.of_le hn)
    ((smooth_collarMap (annulus_ne hx) B).of_le hn) hC hB (mul_nonneg hD₀ h₀)
    (fun j hj => hD' g hg j (hj.trans hi) _) (fun j _ hj => hC' B hB j (hj.trans hi) x hx)
  refine h.trans ?_
  calc
    _ = (Fintype.card (OrderedFinpartition i) : ℝ) * C ^ i * D * B ^ i *
        jetLength m g (collarMap B x).2 := by ring
    _ ≤ L * B ^ m * jetLength m g (collarMap B x).2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hL' i hi) (pow_le_pow_right₀ hB hi) (by positivity)
          (zero_le_one.trans hL)) h₀
    _ = _ := by rw [collarMap_apply]

end Curvature.Extension.Ball
