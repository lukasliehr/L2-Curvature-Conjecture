import Curvature.ProductSlab.Completed.ForcingCurves
import Curvature.ProductSlab.Completed.SmoothPaths

/-!
# Local convergence in space and time

For `st:fd160-1:path-limit` and `st:fd160-1:face-limit`. Convergence in `L²(dt dx)` on the cylinders
`[a,b] × B(0,r)` is stable under sums and products with continuous coefficients and passes to weak
derivatives. It follows from uniform convergence of the slices in `L²(B)` and from convergence of
sources in `L²(I;Ḣ¹)`. For smooth functions it gives convergence in `H¹(dt dx)` on the relatively
compact interior cylinders.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv testD integrable_test_smul)
open Wave (Point dx)
open Wave.Normal

variable {a b : ℝ} {f f' : ℕ → ℝ × Space → ℂ} {u u' : ℝ × Space → ℂ}

theorem cylinder_measurable (a b r : ℝ) :
    MeasurableSet (Icc a b ×ˢ ball (0 : Space) r) := measurableSet_Icc.prod measurableSet_ball

theorem cylinder_strip (r : ℝ) : Icc a b ×ˢ ball (0 : Space) r ⊆ strip a b :=
  prod_mono Subset.rfl (subset_univ _)

/-- Convergence in `L²(dt dx)` on the cylinders `[a,b] × B(0,r)`. -/
structure CylinderLimit (a b : ℝ) (f : ℕ → ℝ × Space → ℂ) (u : ℝ × Space → ℂ) : Prop where
  source : ∀ j, AEStronglyMeasurable (f j) (volume.restrict (strip a b))
  target : AEStronglyMeasurable u (volume.restrict (strip a b))
  limit : ∀ r : ℝ, Tendsto (fun j => eLpNorm (fun p => f j p - u p) 2
    (volume.restrict (Icc a b ×ˢ ball 0 r))) atTop (𝓝 0)

namespace CylinderLimit

theorem congr (h : CylinderLimit a b f u) (hf : ∀ j, EqOn (f j) (f' j) (strip a b))
    (hu : u =ᵐ[volume.restrict (strip a b)] u') : CylinderLimit a b f' u' := by
  have hs : MeasurableSet (strip a b) := measurableSet_Icc.prod MeasurableSet.univ
  refine ⟨fun j => (h.source j).congr ((ae_restrict_iff' hs).mpr (.of_forall fun p hp => hf j hp)),
    h.target.congr hu,fun r => (h.limit r).congr fun j => eLpNorm_congr_ae ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (cylinder_strip r) hu,
    ae_restrict_mem (cylinder_measurable a b r)] with p h₁ h₂
  rw [h₁,hf j (cylinder_strip r h₂)]

theorem add (h : CylinderLimit a b f u) (h' : CylinderLimit a b f' u') :
    CylinderLimit a b (fun j p => f j p + f' j p) fun p => u p + u' p := by
  refine ⟨fun j => (h.source j).add (h'.source j),h.target.add h'.target,fun r => ?_⟩
  have h₁ := (h.limit r).add (h'.limit r)
  rw [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  have m {f : ℕ → ℝ × Space → ℂ} {u : ℝ × Space → ℂ} (h : CylinderLimit a b f u) :=
    ((h.source j).sub h.target).mono_measure (Measure.restrict_mono_set volume (cylinder_strip r))
  refine le_trans (le_of_eq (congrArg (fun F => eLpNorm F 2 _) (funext fun p => ?_)))
    (eLpNorm_add_le (m h) (m h') (by norm_num))
  exact add_sub_add_comm _ _ _ _

theorem smul (h : CylinderLimit a b f u) {c : ℝ × Space → ℝ} (hc : ContinuousOn c (strip a b)) :
    CylinderLimit a b (fun j p => c p • f j p) fun p => c p • u p := by
  have hs : MeasurableSet (strip a b) := measurableSet_Icc.prod MeasurableSet.univ
  have hm := hc.aestronglyMeasurable (μ := volume) hs
  refine ⟨fun j => hm.smul (h.source j),hm.smul h.target,fun r => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) r)
    ).exists_bound_of_continuousOn (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (h.limit r)
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
  filter_upwards [ae_restrict_mem (cylinder_measurable a b r)] with p hp
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right (hC p ⟨hp.1,ball_subset_closedBall hp.2⟩) (norm_nonneg _)

theorem zero : CylinderLimit a b (fun _ _ => 0) fun _ => 0 :=
  ⟨fun _ => aestronglyMeasurable_const,aestronglyMeasurable_const,fun r => by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ × Space → ℂ} {u : ι → ℝ × Space → ℂ}
    (h : ∀ i ∈ s, CylinderLimit a b (f i) (u i)) :
    CylinderLimit a b (fun j p => ∑ i ∈ s, f i j p) fun p => ∑ i ∈ s, u i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem neg (h : CylinderLimit a b f u) : CylinderLimit a b (fun j p => -f j p) fun p => -u p := by
  have h₁ := h.smul (c := fun _ => (-1:ℝ)) continuousOn_const
  simpa only [neg_smul,one_smul] using h₁

/-- The limit of locally square integrable functions is locally square integrable. -/
theorem memLp (h : CylinderLimit a b f u) (hf : ∀ j, ContinuousOn (f j) (strip a b)) (r : ℝ) :
    MemLp u 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) := by
  have m := Measure.restrict_mono_set (volume : Measure (ℝ × Space)) (cylinder_strip (a := a)
    (b := b) r)
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × Space)).restrict (Icc a b ×ˢ ball 0 r)) := by
    rw [strip_measure]
    infer_instance
  obtain ⟨j,hj⟩ := ((h.limit r).eventually_lt_const ENNReal.zero_lt_top).exists
  have h₁ : MemLp (fun p => f j p - u p) 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) :=
    ⟨((h.source j).sub h.target).mono_measure m,hj⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) r)
    ).exists_bound_of_continuousOn ((hf j).mono (prod_mono Subset.rfl (subset_univ _)))
  have h₂ : MemLp (f j) 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) := by
    refine MemLp.of_bound ((h.source j).mono_measure m) C ?_
    filter_upwards [ae_restrict_mem (cylinder_measurable a b r)] with p hp
    exact hC p ⟨hp.1,ball_subset_closedBall hp.2⟩
  exact (h₂.sub h₁).ae_eq (.of_forall fun p => sub_sub_cancel _ _)

theorem locally (h : CylinderLimit a b f u) (hf : ∀ j, ContinuousOn (f j) (strip a b)) :
    LocallyIntegrableOn u (strip a b) volume :=
  strip_integrable fun r => by
    rw [← strip_measure]
    exact h.memLp hf r

/-- Pairings with test functions of the open strip converge. -/
theorem pairing (h : CylinderLimit a b f u) (hf : ∀ j, ContinuousOn (f j) (strip a b))
    {ψ : ℝ × Space → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (ho : tsupport ψ ⊆ openStrip a b) :
    Tendsto (fun j => ∫ p, ψ p • f j p) atTop (𝓝 (∫ p, ψ p • u p)) := by
  obtain ⟨r,hr⟩ := (hs.isCompact.image continuous_snd).isBounded.subset_ball 0
  have hz (p : ℝ × Space) (hp : p ∉ Icc a b ×ˢ ball (0 : Space) r) : ψ p = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => hp ⟨(openStrip_subset (ho h)).1,?_⟩
    exact hr ⟨p,h,rfl⟩
  have he (g : ℝ × Space → ℂ) : ∫ p, ψ p • g p = ∫ p in Icc a b ×ˢ ball 0 r, ψ p • g p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hz p hp,zero_smul]).symm
  haveI : IsFiniteMeasure ((volume : Measure (ℝ × Space)).restrict (Icc a b ×ˢ ball 0 r)) := by
    rw [strip_measure]
    infer_instance
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hψ
  have hψ₂ : MemLp ψ 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) :=
    MemLp.of_bound hψ.aestronglyMeasurable C (.of_forall hC)
  have hi {g : ℝ × Space → ℂ} (hg : MemLp g 2 (volume.restrict (Icc a b ×ˢ ball 0 r))) :
      Integrable (fun p => ψ p • g p) (volume.restrict (Icc a b ×ˢ ball 0 r)) :=
    memLp_one_iff_integrable.mp (hg.smul hψ₂)
  have hu := h.memLp hf r
  have hj (j : ℕ) : MemLp (f j) 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) r)
      ).exists_bound_of_continuousOn ((hf j).mono (prod_mono Subset.rfl (subset_univ _)))
    refine MemLp.of_bound ((h.source j).mono_measure
      (Measure.restrict_mono_set volume (cylinder_strip r))) C ?_
    filter_upwards [ae_restrict_mem (cylinder_measurable a b r)] with p hp
    exact hC p ⟨hp.1,ball_subset_closedBall hp.2⟩
  simp only [he]
  refine tendsto_iff_enorm_sub_tendsto_zero.mpr ?_
  have h₁ := ENNReal.Tendsto.const_mul (a := eLpNorm ψ 2 (volume.restrict (Icc a b ×ˢ ball 0 r)))
    (h.limit r) (.inr hψ₂.2.ne)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  rw [← integral_sub (hi (hj j)) (hi hu)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine le_trans (le_of_eq (congrArg (fun F => eLpNorm F 1 _) (funext fun p => ?_)))
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ((hj j).sub hu).1 hψ₂.1)
  exact (smul_sub _ _ _).symm

/-- Weak derivatives pass to local limits. -/
theorem weak {g : ℕ → ℝ × Space → ℂ} {v : ℝ × Space → ℂ} (h : CylinderLimit a b f u)
    (h' : CylinderLimit a b g v) (hf : ∀ j, ContinuousOn (f j) (strip a b))
    (hg : ∀ j, ContinuousOn (g j) (strip a b)) {vs : List (ℝ × Space)}
    (hw : ∀ j, HasWeakDeriv volume (openStrip a b) vs (f j) (g j)) :
    HasWeakDeriv volume (openStrip a b) vs u v := by
  refine ⟨(h.locally hf).mono_set openStrip_subset,(h'.locally hg).mono_set openStrip_subset,
    fun ψ => ?_⟩
  have t₁ := h'.pairing hg ψ.contDiff.continuous ψ.hasCompactSupport ψ.tsupport_subset
  have t₂ := (h.pairing hf (testD vs ψ).contDiff.continuous (testD vs ψ).hasCompactSupport
    (testD vs ψ).tsupport_subset).const_smul ((-1 : ℝ) ^ vs.length)
  exact tendsto_nhds_unique t₁ (t₂.congr fun j => ((hw j).equation ψ).symm)

end CylinderLimit
end Curvature.ProductSlab
