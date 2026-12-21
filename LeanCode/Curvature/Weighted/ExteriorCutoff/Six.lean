import Curvature.Weighted.ExteriorCutoff.Plateau

/-!
# Weighted sixth power on a smaller exterior

For `st:fd203-1:weighted-exterior` localize the unweighted field
first. Apply the whole-space weighted Sobolev estimate to the
localized field at weight −3/2. All constants are chosen before
the target space.
-/

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Extension.Ball.Density (D₁ D₁_continuous D₁_smul_bound)
open Sobolev (S₃ S₃_pos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b C : ℝ} {η : X → ℝ} {u : X → E}

variable (hC : 0 ≤ C) (hη : Plateau b C η) (hu : ContDiffOn ℝ ∞ u (exterior b))

include hη hu

omit [FiniteDimensional ℝ E] in
theorem plateau_value : size ⊤ 0 (η • u) ≤ size (exterior b) 0 u := by
  have he := (plateau_smooth hη hu).2
  rw [restrict_size (ρ := b) (fun x hx => (he x hx).1),size,size,powWeight_zero,powWeight_zero]
  apply eLpNorm_mono
  intro x
  rw [Pi.smul_apply',norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hη.2.1 x)

include hC

omit [FiniteDimensional ℝ E] in
theorem plateau_gradient : size ⊤ 1 (D₁ (η • u)) ≤ size (exterior b) 1 (D₁ u) +
    ENNReal.ofReal C * size (exterior b) 0 u := by
  have he := (plateau_smooth hη hu).2
  rw [restrict_size (ρ := b) (fun x hx => (he x hx).2)]
  have hm := length_meas (D₁_smooth hu).continuousOn 1
  have hn := (length_meas hu.continuousOn 0).const_smul C
  refine (length_bound (b := length 1 (D₁ u) + C • length 0 u) (plateau_product hη hu)).trans
    ((eLpNorm_add_le hm hn (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC,length_size,length_size]

theorem plateau_total : total ⊤ 1 (η • u) ≤ (1 + ENNReal.ofReal C) *
    (eLpNorm u 2 (vol (exterior b)) + eLpNorm (fun x => weight x • D₁ u x) 2 (vol (exterior b))) := by
  rw [total_one (Ω := ⊤) (plateau_smooth hη hu).1.contDiffOn]
  apply (add_le_add (plateau_value hη hu) (plateau_gradient hC hη hu)).trans
  simp only [size,powWeight_zero,powWeight_one]
  rw [add_mul,one_mul,← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_right le_self_add _)

theorem weighted_six (hm : MemLp u 2 (vol (exterior b)))
    (hd : MemLp (fun x => weight x • D₁ u x) 2 (vol (exterior b))) :
    eLpNorm (fun x => weight x • u x) 6 (vol (exterior (2*b))) ≤
      ENNReal.ofReal (S₃ * (1+C)) * (eLpNorm u 2 (vol (exterior b)) +
        eLpNorm (fun x => weight x • D₁ u x) 2 (vol (exterior b))) := by
  let v := η • u
  have hv : ContDiffOn ℝ ∞ v (⊤ : Region) := (plateau_smooth hη hu).1.contDiffOn
  have ht := plateau_total hC hη hu
  have hh : total ⊤ 1 v < ⊤ :=
    ht.trans_lt (ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.mpr ⟨hm.2,hd.2⟩))
  have ha := (finite_iff (local_all hv 1)).mp hh
  rw [show ((1:ℕ):ℝ)-5/2 = -3/2 by norm_num] at ha
  have hw : eLpNorm (fun x => weight x • gradient ⊤ v x) 2 volume + eLpNorm v 2 volume =
      total ⊤ 1 v := by
    have hg := (local_all hv 1).gradient_unique (first_weak hv)
    rw [vol_top] at hg
    rw [total_one hv,add_comm,size,size,powWeight_zero,powWeight_one,vol_top]
    exact congrArg (_ + ·) (eLpNorm_congr_ae (hg.mono fun _ he => by rw [he]))
  have he : (fun x => weight x • u x) =ᵐ[vol (exterior (2*b))] fun x => weight x • v x := by
    filter_upwards [ae_restrict_mem (exterior (2*b)).isOpen.measurableSet] with x hx
    rw [show v x = η x • u x from rfl,hη.2.2.2.1 x hx,one_smul]
  rw [eLpNorm_congr_ae he,ENNReal.ofReal_mul S₃_pos.le,ENNReal.ofReal_add zero_le_one hC,
    ENNReal.ofReal_one,mul_assoc]
  have h := ha.six_zero_one.2
  rw [hw] at h
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (h.trans (mul_le_mul_right ht _))

omit hC hη hu [FiniteDimensional ℝ E] in
theorem exterior_six (hb : 0 < b) :
    ∃ S : ℝ, 0 < S ∧ ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (u : X → E), ContDiffOn ℝ ∞ u (exterior b) →
      MemLp u 2 (vol (exterior b)) → MemLp (fun x => weight x • D₁ u x) 2 (vol (exterior b)) →
      eLpNorm (fun x => weight x • u x) 6 (vol (exterior (2*b))) ≤
        ENNReal.ofReal S * (eLpNorm u 2 (vol (exterior b)) +
          eLpNorm (fun x => weight x • D₁ u x) 2 (vol (exterior b))) := by
  obtain ⟨C,η,hC,hη⟩ := plateau hb
  exact ⟨S₃ * (1+C),mul_pos S₃_pos (by positivity),fun _ _ _ _ _ hu => weighted_six hC hη hu⟩

end Curvature.Weighted.ExteriorCutoff
