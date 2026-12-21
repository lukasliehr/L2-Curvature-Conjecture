import Curvature.Sharp.SingleBlock.Estimate
import Curvature.Sharp.Single
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Stationary multipliers from the time integral

Lemma `sc:sharp:single-block` (b) uses the constant extensions to
the unit time interval. The mixed and slab norms then become the
two original spatial norms without any additional factors.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class HasWeakGradient)

namespace SingleBlock

theorem fixed_two_eq {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fixed f) 2 (slab 1) = eLpNorm f 2 volume := by
  rw [← tx_two (u := fixed f) hf.comp_snd,tx]
  change eLpNorm (fun _ : ℝ => eLpNorm f 2 volume) 2 (time 1) = _
  rw [eLpNorm_const' _ (by norm_num) (by simp),time_mass,ENNReal.ofReal_one,
    ENNReal.one_rpow,mul_one,enorm_eq_self]

theorem fixed_Q (m : X → ℂ) : Q 1 (fixed m) = eLpNorm m ⊤ volume := by
  rw [Q,xt]
  refine eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)
  change ‖eLpNorm (fun _ : ℝ => m x) 2 (time 1)‖ₑ = _
  rw [eLpNorm_const' _ (by norm_num) (by simp),time_mass,ENNReal.ofReal_one,
    ENNReal.one_rpow,mul_one,enorm_eq_self]

theorem fixed_M {m : X → ℂ} {g : X → PlaneGradient} (hm : MemLp m ⊤ volume)
    (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g) : HasM 1 (fixed m) (fixed g) :=
  ⟨hm.1.comp_snd,(fixed_Q m).trans_lt hm.2,hg.comp_snd (time 1),.of_forall fun _ => hw⟩

theorem endpoint {m : X → ℂ} {g : X → PlaneGradient} (hv : HasM 1 (fixed m) (fixed g))
    (u : L2Class 2 ℂ) {U : SlabL2 1} (hu : ⇑U =ᵐ[slab 1] fixed u)
    {w : L2Class 2 ℂ} (he : ⇑w =ᵐ[volume] fun x => m x * u x) :
    (Multiplier.ofMem hv).action U ⟨1,right_mem_Icc.mpr zero_le_one⟩ = w := by
  apply Lp.ext
  rw [Multiplier.action_apply]
  refine ((Multiplier.ofMem hv).path_ae U _).trans (EventuallyEq.trans ?_ he.symm)
  filter_upwards [ae_rays (Multiplier.ofMem_val hv),ae_rays hu] with x hx hx'
  refine (integral_congr_ae (ae_restrict_of_ae (hx.mul hx'))).trans ?_
  change (∫ _s in Icc (0:ℝ) 1, m x * u x ∂time 1) = _
  rw [time,Measure.restrict_restrict_of_subset Subset.rfl,integral_const,
    Measure.real,Measure.restrict_apply_univ,Real.volume_Icc]
  simp

end SingleBlock

open SingleBlock

theorem stationary (C : Cutoff) {m : X → ℂ} {g : X → PlaneGradient} {N j : ℕ}
    (hN : 1 ≤ N) (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u : L2Class 2 ℂ} (hu : Localized N j u)
    (k : ℕ) {w : L2Class 2 ℂ} (he : ⇑w =ᵐ[volume] fun x => m x * u x) :
    ‖project C k w‖ₑ ≤ ENNReal.ofReal (kernelConstant N ^ 2) *
      ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|)) *
      (eLpNorm m ⊤ volume + eLpNorm g 2 volume) * ‖u‖ₑ := by
  have hv := fixed_M hm hg hw
  have hh : MemLp (fixed u) 2 (slab 1) := (Lp.memLp u).comp_snd (time 1)
  have hl : SlabLocalized 1 N j (fixed u) := ⟨hh.1,.of_forall fun _ => ⟨u,.rfl,hu⟩⟩
  have h := (Multiplier.ofMem hv).block_pointwise C hN (hl.congr hh.coeFn_toLp.symm) k
    ⟨1,right_mem_Icc.mpr zero_le_one⟩
  rw [endpoint hv u hh.coeFn_toLp he,Multiplier.ofMem_size,fixed_two_eq hg.1,
    fixed_Q,add_comm (eLpNorm g 2 volume),Lp.enorm_toLp,fixed_two_eq (Lp.memLp u).1,
    ← Lp.enorm_def] at h
  exact h

end Curvature.Sharp
