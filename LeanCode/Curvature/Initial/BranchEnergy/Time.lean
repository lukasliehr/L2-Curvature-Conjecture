import Curvature.Initial.BranchEnergy.Operators

/-!
# Time norms on a closed prefix

Pointwise comparisons are imposed only on the prefix. All Hilbert
norms here are finite before absorption because the time paths are
continuous through both ends.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open ForcedStrip.Norms (Horizontal)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

variable {r : ℝ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : ℝ → E} {v : ℝ → F} {w : ℝ → G} {C : ℝ}

theorem l2_nonneg (r : ℝ) (u : ℝ → E) : 0 ≤ l2 r u := ENNReal.toReal_nonneg

theorem l2_le (hv : ContinuousOn v (I r)) (h : ∀ t ∈ I r, ‖u t‖ ≤ ‖v t‖) :
    l2 r u ≤ l2 r v :=
  ENNReal.toReal_mono (mem hv).2.ne (eLpNorm_mono_ae ((ae_restrict_mem measurableSet_Icc).mono h))

theorem l2_mul (hv : ContinuousOn v (I r)) (hc : 0 ≤ C)
    (h : ∀ t ∈ I r, ‖u t‖ ≤ C * ‖v t‖) : l2 r u ≤ C * l2 r v := by
  let f (t : ℝ) := C * ‖v t‖
  have hf : ContinuousOn f (I r) := continuousOn_const.mul hv.norm
  refine (l2_le hf (u := u) fun t ht => ?_).trans_eq ?_
  · dsimp [f]
    rw [abs_of_nonneg (mul_nonneg hc (norm_nonneg _))]
    exact h t ht
  change (eLpNorm (C • (fun t => ‖v t‖)) 2 (measure r)).toReal = _
  rw [eLpNorm_const_smul,eLpNorm_norm,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hc]
  rfl

theorem l2_pair (hv : ContinuousOn v (I r)) (hw : ContinuousOn w (I r))
    (h : ∀ t ∈ I r, ‖u t‖ ≤ ‖v t‖ + ‖w t‖) :
    l2 r u ≤ l2 r v + l2 r w := by
  have hf := hv.norm.add hw.norm
  refine (l2_le hf (u := u) fun t ht => ?_).trans ?_
  · rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact h t ht
  have ht := lpNorm_add_le (g := fun t => ‖w t‖) (mem hv).norm (by norm_num)
  rw [← toReal_eLpNorm (mem hf).1,← toReal_eLpNorm (mem hv).norm.1,
    ← toReal_eLpNorm (mem hw).norm.1,eLpNorm_norm,eLpNorm_norm] at ht
  exact ht

theorem l2_pair_mul (hv : ContinuousOn v (I r)) (hw : ContinuousOn w (I r))
    (hc : 0 ≤ C) (h : ∀ t ∈ I r, ‖u t‖ ≤ C * (‖v t‖ + ‖w t‖)) :
    l2 r u ≤ C * (l2 r v + l2 r w) := by
  have hf := hv.norm.add hw.norm
  have he (t : ℝ) : ‖‖v t‖ + ‖w t‖‖ = ‖v t‖ + ‖w t‖ :=
    Real.norm_of_nonneg (by positivity)
  refine (l2_mul hf hc (u := u) fun t ht => ?_).trans
    (mul_le_mul_of_nonneg_left (l2_pair hv hw fun t _ => (he t).le) hc)
  rw [Pi.add_apply,he]
  exact h t ht

theorem sup_le {C : ℝ} (hr : -2 ≤ r) (h : ∀ t ∈ I r, ‖u t‖ ≤ C) :
    PlanarHeat.sup r u ≤ C := by
  letI : Nonempty (I r) := ⟨⟨-2,left_mem_Icc.mpr hr⟩⟩
  exact ciSup_le fun t => h t t.property

theorem le_sup (hu : ContinuousOn u (I r)) {t : ℝ} (ht : t ∈ I r) :
    ‖u t‖ ≤ PlanarHeat.sup r u := by
  have hh : BddAbove (Set.range fun s : I r => ‖u s‖) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    exact ⟨C,by rintro _ ⟨s,rfl⟩; exact hC _ s.property⟩
  exact le_ciSup (f := fun s : I r => ‖u s‖) hh ⟨t,ht⟩

theorem l2_square (hu : ContinuousOn u (I r)) :
    l2 r u ^ 2 = ∫ s, ‖u s‖ ^ 2 ∂measure r := by
  rw [l2,(mem hu).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ s, ‖u s‖ ^ 2 ∂measure r) (n := 2) (by positivity) (by decide)

theorem l2_product (hv : ContinuousOn v (I r)) (hw : ContinuousOn w (I r)) :
    (∫ s, ‖v s‖ * ‖w s‖ ∂measure r) ≤ l2 r v * l2 r w := by
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := measure r)
    (f := fun t => ‖v t‖) (g := fun t => ‖w t‖) Real.HolderConjugate.two_two
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    (by simpa using (mem hv).norm) (by simpa using (mem hw).norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,← l2_square hv,← l2_square hw,
    Real.sqrt_sq (l2_nonneg r v),Real.sqrt_sq (l2_nonneg r w)] using he

end Curvature.Initial.BranchEnergy
