import Curvature.Heat.Profile.Laurent

/-!
# A single heat profile annihilating the prescribed moments

Lemma 22.21 (`st:heat-b:profile-existence`). Normalize once.
Each step preserves total mass and every moment already set
to zero. Any finite set of nonzero integers works.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Heat
namespace Laurent

def bump : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

theorem bump_mass : (1:ℝ)/4 ≤ (∫ x, bump x) ∧ (∫ x, bump x) ≤ 1/2 := by
  have hl := bump.measure_closedBall_le_integral volume
  have hu := bump.integral_le_measure_closedBall volume
  rw [Real.closedBall_eq_Icc,Real.volume_real_Icc] at hl hu
  norm_num [bump] at hl hu ⊢
  exact ⟨hl,hu⟩

theorem initial : Test (bump.normed volume) ∧ moment 0 (bump.normed volume) = 1 := by
  have hs : tsupport (bump.normed volume) ⊆ window := by
    rw [bump.tsupport_normed_eq,Real.closedBall_eq_Icc]
    norm_num [bump,window]
  have h : Test (bump.normed volume) := ⟨bump.contDiff_normed,hs⟩
  refine ⟨h,?_⟩
  simp only [moment,zpow_zero,one_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (f := bump.normed volume) (fun x hx =>
    h.zero fun hm => hx (lt_trans (by norm_num) hm.1))]
  exact bump.integral_normed

theorem prescribe (K : Finset ℤ) (hk : 0 ∉ K) :
    ∃ f, Test f ∧ moment 0 f = 1 ∧ ∀ j ∈ K, moment j f = 0 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨_,initial.1,initial.2,by simp⟩
  | @insert k K _ ih =>
    rw [Finset.mem_insert,not_or] at hk
    obtain ⟨f,hf,hm,hz⟩ := ih hk.2
    refine ⟨kill k f,hf.kill k,?_,?_⟩
    · simp [hf.step,hm]
    intro j hj
    rw [hf.step]
    rcases Finset.mem_insert.mp hj with h|hj
    · subst k
      have hne : (j:ℝ) ≠ 0 := by exact_mod_cast Ne.symm hk.1
      rw [div_self hne,sub_self,zero_mul]
    rw [hz j hj,mul_zero]

end Laurent

theorem profile_exists (N : ℕ) : ∃ n, Moments N n := by
  obtain ⟨f,hf,hm,hz⟩ := Laurent.prescribe
    ((Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0) (Finset.notMem_erase _ _)
  simp only [moment,zpow_zero,one_mul] at hm
  refine ⟨f,hf.smooth,isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hf.support,
    hf.support.trans Laurent.inside,hm,fun j hj hb => ?_⟩
  exact hz j (Finset.mem_erase.mpr ⟨hj,Finset.mem_Icc.mpr (abs_le.mp hb)⟩)

end Curvature.Heat
