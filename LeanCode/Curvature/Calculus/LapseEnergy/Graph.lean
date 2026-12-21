import Curvature.Calculus.LapseEnergy.Bounds

/-!
# Limit in the manifold energy graph

For `st:fd013-1:classical-lapse-energy`, Fatou gives membership
of the pointwise limits at the two exponents. The errors in the
value and differential are then dominated by the respective limits.
The same compact smooth sequence therefore realizes both components
in the closed energy graph.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green.LapseEnergy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

private theorem dominated {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {p : ℝ≥0∞} {f : ℕ → Y → E} {u : Y → E}
    (hp : p ≠ 0) (hpt : p ≠ ⊤) {B : ℝ≥0∞} (hb : B < ⊤)
    (hm : ∀ j, AEStronglyMeasurable (f j) μ) (hc : ∀ j, eLpNorm (f j) p μ ≤ B)
    (he : ∀ j x, ‖f j x - u x‖ ≤ ‖u x‖)
    (hl : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    MemLp u p μ ∧ Tendsto (fun j => eLpNorm (f j - u) p μ) atTop (𝓝 0) := by
  have ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)) := .of_forall hl
  have hu : MemLp u p μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hm ht,
      (Lp.eLpNorm_le_of_ae_tendsto (.of_forall hc) hm ht).trans_lt hb⟩
  refine ⟨hu,Truncation.dominated_zero hp hpt hu (fun j => (hm j).sub hu.1) he ?_⟩
  exact .of_forall fun x => by simpa only [Pi.sub_apply,sub_self] using (hl x).sub_const (u x)

def scale (j : ℕ) := 1 / ((j:ℝ) + 1)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem limit : Tendsto (fun j => 2 * scale j) atTop (𝓝 0) := by
  have h : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [mul_zero] using h.const_mul 2

namespace Data
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n V : M → ℝ} {S : ℝ} (H : Data hg n V)

def seq (j : ℕ) := H.levelTest (scale_pos j)

theorem value_error (j : ℕ) (x : M) :
    ‖(H.seq j).val x - w n x‖ ≤ min ‖w n x‖ (2 * scale j) := by
  obtain ⟨ha,hb,hc⟩ := approx (scale_pos j) x (H.range_w x).1
  change ‖trunc (scale j) (w n) x - w n x‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hb),neg_sub,
    Real.norm_of_nonneg (H.range_w x).1]
  exact le_min (sub_le_self _ ha) hc

theorem value_limit (x : M) :
    Tendsto (fun j => (H.seq j).val x) atTop (𝓝 (w n x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit (fun _ => norm_nonneg _)
      (fun j => (H.value_error j x).trans (min_le_right _ _)))

theorem derivative_limit (x : M) :
    ∀ᶠ j in atTop, differential hg (frame hg) (H.seq j) x = d hg (frame hg) (w n) x := by
  by_cases hx : w n x = 0
  · have hd := frame_min hg (frame hg) (fun y => (H.range_w y).1) hx
    refine .of_forall fun j => ?_
    change d hg (frame hg) (trunc (scale j) (w n)) x = _
    rw [trunc_frame hg _ H.smooth_w,hd,smul_zero]
  · have hp := lt_of_le_of_ne (H.range_w x).1 (Ne.symm hx)
    filter_upwards [limit.eventually_lt_const hp] with j hj
    change d hg (frame hg) (trunc (scale j) (w n)) x = _
    rw [trunc_frame hg _ H.smooth_w,weight_one (scale_pos j) hj.le,one_smul]

theorem derivative_error (j : ℕ) (x : M) :
    ‖differential hg (frame hg) (H.seq j) x - d hg (frame hg) (w n) x‖ ≤
      ‖d hg (frame hg) (w n) x‖ := by
  change ‖d hg (frame hg) (trunc (scale j) (w n)) x - _‖ ≤ _
  have hr := weight_range (scale j) (w n) x
  have h (c : ℝ) (u : X) : c • u - u = (c-1) • u := by rw [sub_smul,one_smul]
  rw [trunc_frame hg _ H.smooth_w,h,norm_smul,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hr.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])

include H

theorem graph (hs : SobolevBound hg S) :
    EnergyGraph (volumeMeasure hg) (tests M) (differential hg (frame hg))
      (w n) (d hg (frame hg) (w n)) := by
  let D := differential hg (frame hg)
  let a := (eLpNorm V 1 (volumeMeasure hg)).toReal
  let B := ENNReal.ofReal (√a)
  have he (j) : eLpNorm (D (H.seq j)) 2 (volumeMeasure hg) ≤ B := by
    have hh : (fun x => ‖D (H.seq j) x‖) = hg.differentialNorm (H.seq j).val :=
      funext fun _ => norm_d hg _ _ _
    rw [← eLpNorm_norm,hh]
    exact H.test_uniform (scale_pos j)
  let Ht := data hg (frame hg) hs
  have hv (j) : eLpNorm (H.seq j).val 6 (volumeMeasure hg) ≤ ENNReal.ofReal (S*√a) := by
    have ha := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg a) (he j)
    have hh := (Ht.sobolev (H.seq j)).trans (mul_le_mul_of_nonneg_left ha hs.1)
    have hm := Ht.tests.value (H.seq j)
    exact (ENNReal.ofReal_toReal hm.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hh)
  obtain ⟨hm,hl⟩ := dominated (μ := volumeMeasure hg) (f := fun j => (H.seq j).val)
    (by norm_num : (6:ℝ≥0∞) ≠ 0) (by norm_num) ENNReal.ofReal_lt_top
    (fun j => (Ht.tests.value (H.seq j)).1) hv
    (fun j x => (H.value_error j x).trans (min_le_left _ _)) H.value_limit
  obtain ⟨hd,hk⟩ := dominated (μ := volumeMeasure hg) (f := fun j => D (H.seq j))
    (u := d hg (frame hg) (w n)) (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) ENNReal.ofReal_lt_top
    (fun j => (Ht.tests.differential (H.seq j)).1) he H.derivative_error
    (fun x => tendsto_const_nhds.congr' ((H.derivative_limit x).mono fun _ h => h.symm))
  exact ⟨hm,hd,H.seq,hl,hk⟩

theorem realization (hs : SobolevBound hg S) :
    ∃ u : Space hs, ⇑u.value =ᵐ[volumeMeasure hg] w n ∧
      ∀ᵐ x ∂volumeMeasure hg, covector u x = mvfderiv I (w n) x := by
  obtain ⟨u,hu,hd⟩ := (EnergySpace.graph_iff (data hg (frame hg) hs)).mp (H.graph hs)
  refine ⟨u,hu,?_⟩
  filter_upwards [hd] with x hx
  rw [covector,hx]
  exact ContinuousLinearMap.ext (evaluate_d hg (frame hg) (w n) x)

theorem norm_mem (hs : SobolevBound hg S) :
    MemLp (hg.differentialNorm (w n)) 2 (volumeMeasure hg) := by
  have hh : (fun x => ‖d hg (frame hg) (w n) x‖) = hg.differentialNorm (w n) :=
    funext fun _ => norm_d hg _ _ _
  rw [← hh]
  exact (H.graph hs).differential.norm

theorem sobolev (hs : SobolevBound hg S) :
    (eLpNorm (w n) 6 (volumeMeasure hg)).toReal ≤
      S * (eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg)).toReal := by
  obtain ⟨u,hu,hd⟩ := (EnergySpace.graph_iff (data hg (frame hg) hs)).mp (H.graph hs)
  have hh : (fun x => ‖d hg (frame hg) (w n) x‖) = hg.differentialNorm n :=
    (funext fun _ => norm_d hg _ _ _).trans (complement_length hg H.smooth)
  rw [← hh,eLpNorm_norm]
  exact (u.norm_representatives hu hd).2

end Data
end Curvature.Green.LapseEnergy
