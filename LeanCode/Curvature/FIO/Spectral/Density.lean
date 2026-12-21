import Curvature.FIO.Spectral.Spaces
import Curvature.Analysis.DominatedNorm
import Curvature.Sobolev.Cutoff
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Removing the null frequency from a compact test

Lemma 9.13(c) (`st:operator-b:spectral-core`). The shrinking inner
cutoff is applied to an already smooth test. Division by the
radius on that same core transfers ordinary density to the homogeneous
energy norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.FIO.Spectral
open Initial.Inversion (S₀)
open Sobolev (cutoff cutoff_one cutoff_zero cutoff_smooth cutoff_le_one cutoff_nonneg)

set_option maxHeartbeats 420000

private def puncture (n : ℕ) (g : X → ℂ) (ξ : X) :=
  (1 - cutoff ((n:ℝ) • ξ)) • g ξ

private theorem puncture_mem (n : ℕ) {g : X → ℂ} (hg : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) : puncture n g ∈ S₀ := by
  have hL : ContDiff ℝ ∞ (fun ξ : X => (n:ℝ) • ξ) := by fun_prop
  have hw : ContDiff ℝ ∞ (fun ξ : X => 1 - cutoff ((n:ℝ) • ξ)) :=
    contDiff_const.sub (cutoff_smooth.comp hL)
  refine ⟨hw.smul hs,
    hg.smul_left (f := fun ξ => 1 - cutoff ((n:ℝ) • ξ)),?_⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hc : Continuous (fun x : X => ‖(n:ℝ) • x‖) := hL.continuous.norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simp : ‖(n:ℝ) • (0:X)‖ < 1))] with x hx
  simp [puncture,cutoff_one (le_of_lt hx)]

private theorem approximate {f : Scalar} {g : X → ℂ} (ha : ⇑f =ᵐ[volume] g)
    (hg : HasCompactSupport g) (hs : ContDiff ℝ ∞ g) :
    f ∈ closure (Set.range entry) := by
  let A (n : ℕ) := {ξ : X | ‖(n:ℝ) • ξ‖ < 2}
  let v (n : ℕ) : S₀ := ⟨_,puncture_mem n hg hs⟩
  have hm (n) : MeasurableSet (A n) := by
    have hc : Continuous (fun ξ : X => ‖(n:ℝ) • ξ‖) := by fun_prop
    exact measurableSet_lt hc.measurable measurable_const
  have ht : ∀ᵐ ξ : X, ∀ᶠ n in atTop, ξ ∉ A n := by
    filter_upwards [Measure.ae_ne volume (0:X)] with ξ h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/‖ξ‖))]
      with n hn
    simp only [A,mem_setOf_eq,not_lt,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mp hn
  have hl := (DominatedNorm.tails (l := atTop) (by norm_num) (by simp) (Lp.memLp f) hm ht).2.1
  refine mem_closure_iff_seq_limit.mpr
    ⟨fun n => entry (v n),fun n => ⟨v n,rfl⟩,(Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) fun n => eLpNorm_mono_ae ?_
  filter_upwards [entry_ae (v n),ha] with ξ he hf
  rw [Pi.sub_apply,he]
  change ‖(1 - cutoff ((n:ℝ) • ξ)) • g ξ - f ξ‖ ≤ _
  rw [hf,sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,norm_neg]
  by_cases hx : ξ ∈ A n
  · rw [indicator_of_mem hx,hf,norm_smul,Real.norm_of_nonneg (cutoff_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _)
  · rw [cutoff_zero (not_lt.mp hx),zero_smul,norm_zero]
    exact norm_nonneg _

theorem entry_dense : DenseRange entry := by
  have hd : Dense {f : Scalar | ∃ g : X → ℂ, f =ᵐ[volume] g ∧
      HasCompactSupport g ∧ ContDiff ℝ ∞ g} := Lp.dense_hasCompactSupport_contDiff (by simp)
  intro x
  refine closure_minimal ?_ isClosed_closure (hd x)
  rintro f ⟨g,ha,hg,hs⟩
  exact approximate ha hg hs

theorem ordinary_dense : DenseRange ordinary := by
  have hd := DenseRange.piMap (f := fun _ : Fin 2 => ⇑entry) (fun _ => entry_dense)
  have he : Function.Surjective (WithLp.toLp 2 : (Fin 2 → Scalar) → H) := fun x => ⟨x.ofLp,rfl⟩
  exact he.denseRange.comp hd (PiLp.continuous_toLp 2 _)

theorem homogeneous_dense : DenseRange homogeneous := by
  have hd := Weighted.scale.symm.surjective.denseRange.comp ordinary_dense
    Weighted.scale.symm.continuous
  intro u
  refine closure_mono ?_ (hd u)
  rintro _ ⟨v,rfl⟩
  refine ⟨fun i => S₀.divide (v i),Weighted.scale.injective ?_⟩
  rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  change Weighted.scale (weighted (includeCore _)) = _
  rw [weighted_eq,core_radius]
  simp only [S₀.multiply_divide]

end Curvature.FIO.Spectral
