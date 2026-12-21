import Curvature.Initial.Annulus
import Curvature.Weighted.Conventions

/-!
# A controlled annulus for the selected extension

Theorem 43.2 (`repair:annulus:theorem`). Use one fixed setup and
the unique fields selected at the low threshold. Only the two
low-order estimates change from square sums to sums of norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real

noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Sym eSym B Choices Setup ReferenceData sumNorm multiNorm Mem
  sum_comparison shellTransition shellA holderNorm envelope)
open Extension.Classical.Final (extensionConstant extensionConstant_ge envelope_sum_sq_bound)

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000

variable {c : Choices} {S : Setup c} {d : Input}

private theorem compare (u k : X → Sym) :
    sumNorm ⊤ 2 (-1/2) u + sumNorm ⊤ 1 (-3/2) k ≤ ENNReal.ofReal (√10) *
      (multiNorm ⊤ 2 (-1/2) u + multiNorm ⊤ 1 (-3/2) k) := by
  have h₂ : Fintype.card (Weighted.JetIndex 2) = 10 :=
    (Weighted.jetIndex_card _).trans (by decide)
  have h₁ : Fintype.card (Weighted.JetIndex 1) = 4 :=
    (Weighted.jetIndex_card _).trans (by decide)
  rw [mul_add]
  refine add_le_add ((sum_comparison ..).2.trans ?_) ((sum_comparison ..).2.trans ?_)
  · rw [h₂,Nat.cast_ofNat]
  · rw [h₁,Nat.cast_ofNat]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by norm_num))) _

private theorem guarantees (r : ReferenceData S) (hr : r.input = d.data) :
    Guarantees S d (hr ▸ r.fields) (max 1 (√10 * extensionConstant S.C_low))
      (fun m => max 1 (S.Cann m)) (fun w => max 1 (S.Ctame w)) := by
  obtain ⟨a,ha⟩ := r
  change a = d.data at hr
  subst a
  let r : ReferenceData S := ⟨d.data,ha⟩
  let K := extensionConstant S.C_low
  have hK : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 2).trans (extensionConstant_ge S.C_low_ge)
  have hC : K ≤ max 1 (√10*K) := (le_mul_of_one_le_left hK
    (Real.one_le_sqrt.mpr (by norm_num))).trans (le_max_right _ _)
  obtain ⟨_,⟨hl,hd⟩,ht,_,ha'⟩ := r.conclusion
  have hm := ENNReal.add_lt_top.mp (hl.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top d.data.δ_finite))
  refine ⟨⟨r.fields.g_smooth,r.fields.k_smooth⟩,⟨r.metric,r.length_complete,r.constraints⟩,
    r.fields.elliptic,⟨r.agreement.1.mono Extension.Classical.unitBall_subset,
      r.agreement.2.mono Extension.Classical.unitBall_subset⟩,⟨⟨?_,hm.1⟩,⟨?_,hm.2⟩⟩,?_,?_,?_,?_,?_⟩
  · exact Weighted.classical_localSobolev
      ((r.fields.g_smooth.sub contDiff_const).contDiffOn.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  · exact Weighted.classical_localSobolev
      (r.fields.k_smooth.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  · rw [d.eta_eq]
    refine (compare _ _).trans ((mul_le_mul_right hl _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
  · intro x
    rw [d.eta_eq]
    exact (hd x).trans (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg)
  · intro m
    rw [d.eta_eq]
    exact (add_le_add (cNorm_le _ _ c.α _) (cNorm_le _ _ c.α _)).trans
      ((ha' m).2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_right _ _) ENNReal.toReal_nonneg)))
  · intro j hj
    exact (ht j hj).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  · intro m R hR
    rw [d.eta_eq]
    exact ((ha' m).1 R hR).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        ENNReal.toReal_nonneg) (by linarith)))

def witness (S : Setup c) : Witness S S.δ_star where
  threshold := ⟨S.δ_star_range.1,min_le_left _ _⟩
  C := max 1 (√10 * extensionConstant S.C_low)
  Cm m := max 1 (S.Cann m)
  T w := max 1 (S.Ctame w)
  ge_one := le_max_left _ _
  annular_pos _ := zero_lt_one.trans_le (le_max_left _ _)
  tame_pos _ _ := zero_lt_one.trans_le (le_max_left _ _)
  bounds d hd := by
    let r : ReferenceData S := ⟨d.data,d.eta_eq.symm.trans_lt hd⟩
    rw [← selected_unique S d _ r.fields]
    exact guarantees r rfl

theorem controlled (c : Choices) : ∃ S : Setup c, Nonempty (Witness S S.δ_star) := by
  obtain ⟨S⟩ := Extension.Classical.setup_exists c
  exact ⟨S,⟨witness S⟩⟩

namespace Witness

variable {δ : ℝ} (W : Witness S δ)

theorem at_threshold {η₀ : ℝ} (hη : η₀ ∈ Ioo (0:ℝ) δ)
    (hd : d.η ≤ ENNReal.ofReal η₀) :
    let hs := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff W.threshold.1).mpr hη.2)
    Guarantees S d (selected S d (hs.le.trans
      (ENNReal.ofReal_le_ofReal W.threshold.2))) W.C W.Cm W.T :=
  W.bounds d (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff W.threshold.1).mpr hη.2))

theorem dyadic (hd : d.η < ENNReal.ofReal δ) :
    let w := selected S d (hd.le.trans (ENNReal.ofReal_le_ofReal W.threshold.2))
    (∑' j : ℕ, envelope d.η.toReal (j+3) ^ 2) ≤ W.C * d.η.toReal ^ 2 ∧
    ∀ m j : ℕ, 3 ≤ j →
      let R := Extension.Classical.radius j
      holderNorm shellA m c.α (fun x => w.g (R • x) - eSym) +
        holderNorm shellA m c.α (fun x => R • w.k (R • x)) ≤
      ENNReal.ofReal (W.Cm m * R ^ (-1/2 : ℝ) * envelope d.η.toReal j) :=
  ⟨envelope_sum_sq_bound _ (le_trans (by norm_num : (1:ℝ)/4 ≤ 1) W.ge_one),
    fun m j hj => ((W.bounds d hd).scaled m).dyadic j hj⟩

end Witness
end Curvature.Initial.Annulus
