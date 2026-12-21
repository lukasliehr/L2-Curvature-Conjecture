import Curvature.Einstein.State.Graph
import Curvature.Einstein.TameProduct
import Curvature.Einstein.FluxEstimate

/-!
# Products in the spatial derivatives on a truncated end

Part 1, `st:fe001-1:waves`, Step 2. A product can be dominated by a
product of full derivative lengths, allowing arbitrary component choices,
repetitions, and bounded measurable coefficients. The graph estimate
needs the pointwise bound before composition with a height.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves

open Sobolev (axis)
open Weighted (degree Index JetIndex MemSobolev unweightedNorm euclideanConstant)
open Iteration (Domain size)

abbrev Tuple (p : ℕ) (V : Type*) [NormedAddCommGroup V] :=
  PiLp 2 (fun _ : JetIndex p => V)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ℕ} {u : Domain → V} {M : ℝ}

/-- The multi-index list includes the field itself exactly once. -/
def Z (p : ℕ) (u : Domain → V) (x : Domain) : Tuple p V :=
  WithLp.toLp 2 fun α => Mixed.derivs axis α.val u x

theorem le_Z {α : Index} (hα : degree α ≤ p) (u : Domain → V) (x : Domain) :
    ‖Mixed.derivs axis α u x‖ ≤ ‖Z p u x‖ :=
  PiLp.norm_apply_le (Z p u x) (⟨α,Sobolev.mem_indices.mpr hα⟩ : JetIndex p)

omit [InnerProductSpace ℝ V] in
theorem tuple_norm_sq {F : Domain → Tuple p V} (h : MemLp F 2 volume) :
    lpNorm F 2 volume ^ 2 = ∑ α, lpNorm (fun x => F x α) 2 volume ^ 2 := by
  have hc : ∀ α, MemLp (fun x => F x α) 2 volume := memLp_piLp_iff.mp h
  rw [GraphFlux.square_norm h]
  simp_rw [GraphFlux.square_norm (hc _), PiLp.norm_sq_eq_of_L2]
  exact integral_finsetSum _ fun α _ => GraphFlux.square_integrable (hc α)

variable [FiniteDimensional ℝ V]

theorem norm_Z (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ p u) :
    MemLp (Z p u) 2 volume ∧ lpNorm (Z p u) 2 volume = size p u := by
  have hc : ContDiffOn ℝ p u (⊤ : Weighted.Region) :=
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have hj (α : JetIndex p) : MemLp (Mixed.derivs axis α.val u) 2 volume := by
    rw [Mixed.derivs_axis]
    exact ⟨(Sobolev.directional_contDiff hs _).continuous.aestronglyMeasurable,
      by rw [← Weighted.vol_top]; exact (weak_jets hc).2.2.1.mp hm α⟩
  have hz : MemLp (Z p u) 2 volume := memLp_piLp_iff.mpr hj
  refine ⟨hz, (sq_eq_sq₀ lpNorm_nonneg ENNReal.toReal_nonneg).mp ?_⟩
  have h := (weak_jets hc).2.2.2
  simp only [Weighted.vol_top, ← Mixed.derivs_axis] at h
  rw [tuple_norm_sq hz, ← ENNReal.toReal_pow, h,
    ENNReal.toReal_sum (fun α _ => ENNReal.pow_ne_top (hj α).2.ne)]
  exact Finset.sum_congr rfl fun α _ => by
    rw [ENNReal.toReal_pow, toReal_eLpNorm (hj α).1]
    rfl

theorem factor_sup (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ p u) (hM : size p u ≤ M)
    {α : Index} (hα : 2 + degree α ≤ p) (x : Domain) :
    ‖Mixed.derivs axis α u x‖ ≤ euclideanConstant.toReal * M := by
  have h := Tame.factor_sup hs hm hα
  rw [← Sobolev.continuous_sup_eq_eLpNorm (Tame.factor_continuous hs α)] at h
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top Weighted.euclideanConstant_finite.ne hm.2.ne)
    ((le_iSup (fun y => ‖Tame.factor α u y‖ₑ) x).trans h)
  rw [toReal_enorm, Tame.factor, norm_norm, ENNReal.toReal_mul, ← Mixed.derivs_axis] at he
  exact he.trans (mul_le_mul_of_nonneg_left hM ENNReal.toReal_nonneg)

variable {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → Index}

theorem product_pointwise (hp : 2 ≤ p) (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ p u)
    (hM : size p u ≤ M) (hb : (∑ i, (degree (β i) + 1)) ≤ p + 1) (x : Domain) :
    (∏ i, ‖Mixed.derivs axis (β i) u x‖) ≤
      (euclideanConstant.toReal * M) ^ (Fintype.card ι - 1) * ‖Z p u x‖ := by
  classical
  let b := fun i => degree (β i) + 1
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have h : b i + ∑ j ∈ Finset.univ.erase i, b j ≤ p + 1 :=
    (Finset.univ.add_sum_erase b hi).le.trans hb
  have h₁ : degree (β i) ≤ p := by unfold b at h; omega
  have h₂ (j) (hj : j ∈ Finset.univ.erase i) : 2 + degree (β j) ≤ p := by
    have H := hmax j (Finset.mem_univ _)
    have H' := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hj
    unfold b at h H H'
    omega
  rw [← Finset.mul_prod_erase _ _ hi, mul_comm]
  refine mul_le_mul ?_ (le_Z h₁ u x) (norm_nonneg _) ?_
  · simpa only [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_univ] using
      Finset.prod_le_prod (s := Finset.univ.erase i) (fun _ _ => norm_nonneg _)
        (fun j hj => factor_sup hs hm hM (h₂ j hj) x)
  · exact pow_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (le_trans ENNReal.toReal_nonneg hM)) _

/-- Weight at most p+2 and degrees at most p force total derivative
order at most p. The two-factor borderline at p=2 is covered by the
L³-L⁶ case of `mixed_product`. -/
theorem product_two (hp : 2 ≤ p) (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ p u)
    (hM : size p u ≤ M) (hb : (∑ i, (degree (β i) + 1)) ≤ p + 2)
    (hd : ∀ i, degree (β i) ≤ p) :
    eLpNorm (fun x => ∏ i, ‖Mixed.derivs axis (β i) u x‖) 2 volume ≤
      ENNReal.ofReal ((euclideanConstant.toReal * M) ^ Fintype.card ι) := by
  classical
  have hon : (∑ i, degree (β i)) ≤ p := by
    by_cases h : Fintype.card ι = 1
    · obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp h
      rw [Finset.sum_eq_single i (fun j _ hj => (hj (hi j)).elim) (by simp)]
      exact hd i
    have hn := Fintype.card_pos (α := ι)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hb
    omega
  obtain ⟨c,hc,H⟩ := mixed_product (w := fun _ : ι => u) (β := β) Finset.univ_nonempty hp hon
    (fun _ _ => hs) (fun _ _ => hm)
  have he : (fun x => ∏ i, ‖Mixed.derivs axis (β i) u x‖) =
      jetProduct Finset.univ β (fun _ => u) := by
    funext x
    simp only [jetProduct, Tame.factor, Mixed.derivs_axis]
  have hM' : 0 ≤ M := ENNReal.toReal_nonneg.trans hM
  have hl (i) (hi : i ∈ Finset.univ) : unweightedNorm ⊤ (2+c i) u ≤ ENNReal.ofReal M := by
    have hh := (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi).trans hc
    exact (Extension.Classical.Boundary.unweighted_mono _ _ (show 2 + c i ≤ p by omega)).trans
      ((ENNReal.ofReal_toReal hm.2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hM))
  rw [he, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal Weighted.euclideanConstant_finite.ne, mul_pow]
  exact H.trans (mul_le_mul_right (by simpa using Finset.prod_le_prod' hl) _)

/-- A measurable scalar output can include any bounded coefficient and
any component contractions dominated by the full jet lengths. -/
theorem term_two (hp : 2 ≤ p) (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ p u)
    (hM : size p u ≤ M) (hb : (∑ i, (degree (β i) + 1)) ≤ p + 2)
    (hd : ∀ i, degree (β i) ≤ p) {c : ℝ} (hc : 0 ≤ c)
    {f : Domain → ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ x, |f x| ≤ c * ∏ i, ‖Mixed.derivs axis (β i) u x‖) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤
      c * (euclideanConstant.toReal * M) ^ Fintype.card ι := by
  let g := fun x => ∏ i, ‖Mixed.derivs axis (β i) u x‖
  have he : ∀ᵐ x ∂volume, ‖f x‖ ≤ c * ‖g x‖ := .of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ g x from
      Finset.prod_nonneg fun _ _ => norm_nonneg _)]
    exact h x
  have hk := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans
    (mul_le_mul_right (product_two hp hs hm hM hb hd) _)
  rw [← ENNReal.ofReal_mul hc] at hk
  have hM' : 0 ≤ M := ENNReal.toReal_nonneg.trans hM
  exact ⟨⟨hf,hk.trans_lt ENNReal.ofReal_lt_top⟩,
    by rw [← toReal_eLpNorm hf]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hk⟩

end Curvature.Einstein.EndWaves
