import Curvature.Harmonic.ComposeCutoff.Slots
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence and the leading linear term

For `st:fd019-2:compose-cutoff` the limiting range on the closure is
compact. Uniform convergence is needed only on the open set itself.
This also covers the empty set and does not require extending the
approximants to a common neighbourhood of the closure.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {O : Set X}

/-- A continuous map preserves uniform convergence when the range of
the limit lies in a fixed compact set. -/
theorem postcomp {f : ℕ → X → E} {u : X → E}
    (hk : IsCompact (closure O)) (hu : ContinuousOn u (closure O))
    (h : TendstoUniformlyOn f u atTop O) {φ : E → F} (hφ : Continuous φ) :
    TendstoUniformlyOn (fun n => φ ∘ f n) (φ ∘ u) atTop O := by
  intro s hs
  have he := (hk.image_of_continuousOn hu).uniformContinuousAt_of_continuousAt
    φ (fun _ _ => hφ.continuousAt) hs
  filter_upwards [h _ he] with n hn x hx
  exact hn x hx (mem_image_of_mem u (subset_closure hx))

theorem uniform_pair {f : ℕ → X → E} {u : X → E} {g : ℕ → X → F} {v : X → F}
    (hf : TendstoUniformlyOn f u atTop O) (hg : TendstoUniformlyOn g v atTop O) :
    TendstoUniformlyOn (fun n x => (f n x, g n x)) (fun x => (u x,v x)) atTop O := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε,
    Metric.tendstoUniformlyOn_iff.mp hg ε hε] with n h k x hx
  exact max_lt (h x hx) (k x hx)

theorem uniform_family {ι : Type*} [Fintype ι] {f : ℕ → X → ι → E} {u : X → ι → E}
    (hf : ∀ i, TendstoUniformlyOn (fun n x => f n x i) (fun x => u x i) atTop O) :
    TendstoUniformlyOn f u atTop O := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (hf i) ε hε]
    with n hn x hx
  exact (dist_pi_lt_iff hε).mpr fun i => hn i x hx

theorem uniform_sum {ι : Type*} {f : ι → ℕ → X → E} {u : ι → X → E} (s : Finset ι)
    (h : ∀ i ∈ s, TendstoUniformlyOn (f i) (u i) atTop O) :
    TendstoUniformlyOn (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, u i x) atTop O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      .of_forall fun n x _ => by simpa
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem uniform_two {f : ℕ → X → E} {u : X → E}
    (ho : IsOpen O) (hk : IsCompact (closure O)) (h : TendstoUniformlyOn f u atTop O) :
    Tendsto (fun n => eLpNorm (f n - u) 2 (volume.restrict O)) atTop (𝓝 0) := by
  let μ := volume.restrict O
  have hm : μ univ ^ (2:ℝ≥0∞).toReal⁻¹ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    rw [show μ = _ from rfl, Measure.restrict_apply_univ]
    exact (lt_of_le_of_lt (measure_mono subset_closure) hk.measure_lt_top).ne
  have ht := ENNReal.Tendsto.mul_const (sup_of_uniform h) (.inr hm)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  apply eLpNorm_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using le_iSup₂_of_le x hx le_rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Subtract the leading derivative error first. The remaining error
only needs uniform convergence. -/
theorem two_of_leading {A : ℕ → X → E →L[ℝ] F} {B : X → E →L[ℝ] F}
    {f : ℕ → X → E} {v : ℕ → X → F} {w : X → F} (ho : IsOpen O) (hk : IsCompact (closure O))
    (hA : TendstoUniformlyOn A B atTop O) (hB : ContinuousOn B (closure O))
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict O)) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ContinuousOn (A n) O ∧ ContinuousOn (f n) O ∧ ContinuousOn (v n) O)
    (hw : ContinuousOn w O)
    (he : TendstoUniformlyOn (fun n x => v n x - A n x (f n x)) w atTop O) :
    Tendsto (fun n => eLpNorm (v n - w) 2 (volume.restrict O)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hB
  have ht := (ENNReal.Tendsto.const_mul (a := ‖C+1‖ₑ) hf (.inr enorm_ne_top)).add
    (uniform_two ho hk he)
  rw [mul_zero,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp hA 1 zero_lt_one] with n hn h
  let P := fun x => A n x (f n x)
  have hc : ContinuousOn P O := hn.1.clm_apply hn.2.1
  have eq : v n - w = P + ((v n - P) - w) := by abel
  rw [eq]
  refine (eLpNorm_add_le (hc.aestronglyMeasurable ho.measurableSet)
    (((hn.2.2.sub hc).sub hw).aestronglyMeasurable ho.measurableSet) (by norm_num)).trans
    (add_le_add ?_ le_rfl)
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have hx' := dist_triangle (0 : E →L[ℝ] F) (B x) (A n x)
  rw [dist_zero_left,dist_zero_left] at hx'
  have hb : ‖A n x‖ ≤ ‖C+1‖ := by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact hx'.trans (add_le_add (hC x (subset_closure hx)) (h x hx).le)
  rw [Pi.smul_apply, norm_smul]
  exact ((A n x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end Curvature.Harmonic.Mixed
