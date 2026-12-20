import Curvature.Harmonic.Transition.Absorption.Scalar
import Curvature.Harmonic.Transition.Inverse.Basic

/-!
# L² bounds before absorption in the transition estimate

For Step 3 of `st:fd019-2:atlas`, keep the finite family of localized
derivatives fixed when estimating each summand of the equation. Terms
that tend to zero in L² and terms with a single derivative of the
coefficient are then added with the same sum of L∞ and L³ sizes.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField Strong measure)
open RicciCoordinates (part)
open Absorption (cost cost_nonneg)

variable {ι : Type*} [Fintype ι] {u : ι → ℕ → Scalar} {U V : Set X} {c : X} {R : ℝ}
    {φ : Scalar} {f g w : ℕ → Scalar} {A : ℕ → MetricField} {B : MetricField}

namespace Differentiated

structure Controlled (V : Set X) (u : ι → ℕ → Scalar) (f : ℕ → Scalar) : Prop where
  mem : ∀ n, MemLp (f n) 2 (volume.restrict V)
  bound : ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (eLpNorm (f n) 2 (volume.restrict V)).toReal ≤ b n + C * ∑ j, cost V (u j n)

namespace Controlled

theorem small (hf : Strong (volume.restrict V) 2 f 0) : Controlled V u f := by
  have ht := hf.tendsto
  simp only [sub_zero] at ht
  refine ⟨hf.mem,0,_,(ENNReal.tendsto_toReal_zero_iff fun n => (hf.mem n).2.ne).mpr ht,?_⟩
  simp

theorem congr (hf : Controlled V u f) (ho : IsOpen V)
    (he : ∀ n, ∀ x ∈ V, f n x = g n x) : Controlled V u g := by
  have hh (n) : f n =ᵐ[volume.restrict V] g n :=
    (ae_restrict_mem ho.measurableSet).mono (he n)
  obtain ⟨C,b,hb,h⟩ := hf.bound
  refine ⟨fun n => (hf.mem n).ae_eq (hh n), C, b, hb, ?_⟩
  filter_upwards [h] with n hn
  rwa [← eLpNorm_congr_ae (hh n)]

theorem add (hf : Controlled V u f) (hg : Controlled V u g) :
    Controlled V u (fun n x => f n x + g n x) := by
  obtain ⟨C,b,hb,h⟩ := hf.bound
  obtain ⟨D,a,ha,k⟩ := hg.bound
  refine ⟨fun n => (hf.mem n).add (hg.mem n), C+D, fun n => b n + a n,
    by simpa only [add_zero] using hb.add ha, ?_⟩
  filter_upwards [h,k] with n hn kn
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hf.mem n).2.ne,(hg.mem n).2.ne⟩)
    (eLpNorm_add_le (hf.mem n).1 (hg.mem n).1 (by norm_num : (1:ℝ≥0∞) ≤ 2))
  rw [ENNReal.toReal_add (hf.mem n).2.ne (hg.mem n).2.ne] at hl
  exact hl.trans ((add_le_add hn kn).trans_eq (by ring))

theorem sub (hf : Controlled V u f) (hg : Controlled V u g) :
    Controlled V u (fun n x => f n x - g n x) := by
  have h : Controlled V u (fun n => -g n) := by
    refine ⟨fun n => (hg.mem n).neg, ?_⟩
    simpa only [eLpNorm_neg] using hg.bound
  simpa only [Pi.neg_apply,sub_eq_add_neg] using hf.add h

theorem sum {κ : Type*} [Fintype κ] {v : κ → ℕ → Scalar}
    (h : ∀ i, Controlled V u (v i)) :
    Controlled V u (fun n x => ∑ i, v i n x) := by
  classical
  suffices ∀ s : Finset κ, Controlled V u (fun n x => ∑ i ∈ s, v i n x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact small ⟨fun _ => MemLp.zero,MemLp.zero,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem holder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderTriple p q 2]
    {F : Scalar} (hf : Strong (volume.restrict V) p f F)
    (hg : ∀ n, MemLp (g n) q (volume.restrict V)) (i : ι)
    (he : ∀ n, (eLpNorm (g n) q (volume.restrict V)).toReal ≤ cost V (u i n)) :
    Controlled V u (fun n x => f n x * g n x) := by
  let C := ‖hf.limit.toLp F‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun n => (hg n).mul' (hf.mem n), C, fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [hf.tends_toLp.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  have hb : (eLpNorm (f n) p (volume.restrict V)).toReal ≤ C := by
    rw [← Lp.norm_toLp _ (hf.mem n)]
    exact hn.le
  have hp := ENNReal.toReal_mono (ENNReal.mul_ne_top (hf.mem n).2.ne (hg n).2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (r := 2) (hg n).1 (hf.mem n).1)
  rw [ENNReal.toReal_mul] at hp
  rw [zero_add]
  exact hp.trans (mul_le_mul hb ((he n).trans (Finset.single_le_sum
    (f := fun j => cost V (u j n)) (fun _ _ => cost_nonneg _ _) (mem_univ i)))
    ENNReal.toReal_nonneg hC)

theorem top {F : Scalar} (hf : Strong (volume.restrict V) 2 f F)
    (i : ι) (hu : ∀ n, MemLp (u i n) ⊤ (volume.restrict V)) :
    Controlled V u (fun n x => f n x * u i n x) :=
  holder hf hu i fun _ => le_add_of_nonneg_right (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem derivative {F : Scalar} (hf : Strong (volume.restrict V) 6 f F)
    (i : ι) (a : Fin 3) (hu : ∀ n, MemLp (part a (u i n)) 3 (volume.restrict V)) :
    Controlled V u (fun n x => f n x * part a (u i n) x) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  haveI : ENNReal.HolderTriple 6 3 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  refine holder hf hu i fun n => le_add_of_nonneg_of_le ENNReal.toReal_nonneg ?_
  exact Finset.single_le_sum (f := fun b =>
    (eLpNorm (part b (u i n)) 3 (volume.restrict V)).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (mem_univ a)

end Controlled
end Differentiated
end Curvature.Harmonic.Transition
