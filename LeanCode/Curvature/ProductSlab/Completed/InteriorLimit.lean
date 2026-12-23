import Curvature.ProductSlab.Completed.CylinderLimit

/-!
# Interior convergence in `H¹(dt dx)`

For `st:fd160-1:path-limit` and `st:fd160-1:face-limit`. Uniform convergence of slices and
convergence of sources in `L²(I;Ḣ¹)` give convergence on the cylinders. Functions which are smooth
on the closed strip converge in `H¹(dt dx)` on the relatively compact interior cylinders if they and
their partial derivatives converge on the cylinders, and the limits are the weak derivatives.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (ofFunction weakDeriv_iff)
open _root_.Curvature.Sobolev (HasWeakDeriv)
open Wave (Point dx)
open Wave.Normal

variable {a b : ℝ} {f : ℕ → ℝ × Space → ℂ} {u : ℝ × Space → ℂ}

section Slices

/-- A slice bound gives a bound on the cylinder. -/
theorem cylinder_slices {X : Type*} [NormedAddCommGroup X] {g : ℝ × Space → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (strip a b))) {U : ℝ → X} {c : ℝ≥0∞} {r : ℝ}
    (hc : c ≠ ⊤) (h : ∀ᵐ t ∂stripTime a b,
      eLpNorm (fun x => g (t,x)) 2 (volume.restrict (ball 0 r)) ≤ c * ‖U t‖ₑ) :
    eLpNorm g 2 (volume.restrict (Icc a b ×ˢ ball 0 r)) ≤ c * eLpNorm U 2 (stripTime a b) := by
  have hs : (volume : Measure (ℝ × Space)).restrict (strip a b) =
      (stripTime a b).prod volume := by
    rw [strip_measure,Measure.restrict_univ]
  obtain ⟨g',hg',he⟩ := hg
  have h₀ := he
  rw [hs] at h₀
  have h₁ := Measure.ae_ae_of_ae_prod h₀
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (cylinder_strip r) he),strip_measure]
  refine square_prod_le hg'.measurable hc ?_
  filter_upwards [h,h₁] with t ht k
  rwa [eLpNorm_congr_ae (ae_restrict_of_ae k)] at ht

/-- Uniform convergence of the slices gives convergence on the cylinders. -/
theorem UniformLimit.cylinder {v : ℝ → Space → ℂ}
    (h : UniformLimit a b (fun j t x => f j (t,x)) v)
    (hf : ∀ j, ContinuousOn (f j) (strip a b)) (hu : Joint a b v u) : CylinderLimit a b f u := by
  have hs : MeasurableSet (strip a b) := measurableSet_Icc.prod MeasurableSet.univ
  have hj (j : ℕ) := (hf j).aestronglyMeasurable (μ := volume) hs
  refine ⟨hj,hu.measurable.aestronglyMeasurable,fun r => ?_⟩
  have h₁ := ENNReal.Tendsto.mul_const (b := eLpNorm (fun _ : ℝ => (1:ℝ)) 2 (stripTime a b)) (h r)
    (.inr (memLp_const (1:ℝ)).2.ne)
  rw [zero_mul] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [(h r).eventually_lt_const ENNReal.zero_lt_top] with j hfin
  refine cylinder_slices ((hj j).sub hu.measurable.aestronglyMeasurable) hfin.ne ?_
  filter_upwards [hu.slices,ae_restrict_mem measurableSet_Icc] with t ht hm
  rw [enorm_one,mul_one]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (le_iSup (fun t : Icc a b =>
    eLpNorm (fun x => f j (t,x) - v t x) 2 (volume.restrict (ball 0 r))) ⟨t,hm⟩)
  filter_upwards [ae_restrict_of_ae ht] with x hx
  rw [Pi.sub_apply,hx]

/-- Convergence of sources in `L²(I;Ḣ¹)` gives convergence on the cylinders. -/
theorem hom_cylinder {F : ℕ → HomForcing a b} {F₀ : HomForcing a b} (l : Tendsto F atTop (𝓝 F₀))
    (hf : ∀ j, ContinuousOn (f j) (strip a b))
    (hF : ∀ j, ∀ᵐ t ∂stripTime a b, (fun x => f j (t,x)) =ᵐ[volume] (F j t).value)
    (hu : Joint a b (fun t => (F₀ t).value) u) : CylinderLimit a b f u := by
  have hs : MeasurableSet (strip a b) := measurableSet_Icc.prod MeasurableSet.univ
  have hj (j : ℕ) := (hf j).aestronglyMeasurable (μ := volume) hs
  refine ⟨hj,hu.measurable.aestronglyMeasurable,fun r => ?_⟩
  have h₁ := ENNReal.Tendsto.const_mul (a := ‖homLocal (ball (0 : Space) r)‖ₑ)
    (tendsto_iff_enorm_sub_tendsto_zero.mp l) (.inr enorm_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  rw [Lp.enorm_def]
  refine cylinder_slices ((hj j).sub hu.measurable.aestronglyMeasurable) enorm_ne_top ?_
  filter_upwards [hu.slices,hF j,hom_sub (F j) F₀] with t h₁ h₂ h₃
  have he : (fun x => (f j - u) (t,x)) =ᵐ[volume.restrict (ball 0 r)]
      homLocal (ball 0 r) ((F j - F₀) t) := by
    refine EventuallyEq.trans ?_ (homLocal_ae _).symm
    filter_upwards [ae_restrict_of_ae h₁,ae_restrict_of_ae h₂,ae_restrict_of_ae h₃] with x e₁ e₂ e₃
    rw [Pi.sub_apply,e₁,e₂,e₃]
  rw [eLpNorm_congr_ae he,← Lp.enorm_def]
  exact (homLocal (ball 0 r)).le_opENorm _

end Slices

/-- Convergence of functions, which are smooth in the open strip, in the `H¹(dt dx)` norm of the
function and its first partial derivatives on every relatively compact interior cylinder
`[c,d] × B(0,r)`. The limits `P i` are the weak partials of the limit u. -/
structure H1Limit (a b : ℝ) (f : ℕ → ℝ × Space → ℂ) (u : ℝ × Space → ℂ)
    (P : Fin 4 → ℝ × Space → ℂ) : Prop where
  weak : ∀ i, HasWeakDeriv volume (openStrip a b) [direction (d := 3) i] u (P i)
  value : ∀ c d r : ℝ, a < c → d < b → Tendsto (fun j => eLpNorm (fun p => f j p - u p) 2
    (volume.restrict (Icc c d ×ˢ ball 0 r))) atTop (𝓝 0)
  first : ∀ i, ∀ c d r : ℝ, a < c → d < b → Tendsto (fun j => eLpNorm (fun p =>
    fderiv ℝ (f j) p (direction (d := 3) i) - P i p) 2
      (volume.restrict (Icc c d ×ˢ ball 0 r))) atTop (𝓝 0)

section Interior

variable {P₀ : ℝ × Space → ℂ} {P : Fin 3 → ℝ × Space → ℂ}

theorem open_strip : (openStrip a b : Set (Point 3)) ⊆ Ioo a b ×ˢ univ := Subset.rfl

theorem smooth_weak_time {g : ℝ × Space → ℂ} (hg : ContDiffOn ℝ ∞ g (strip a b))
    (hc : ContinuousOn (timeD a b g) (strip a b)) :
    HasWeakDeriv volume (openStrip a b) [direction (d := 3) 0] g (timeD a b g) := by
  have h := hg.mono openStrip_subset
  exact (weakDeriv_iff (h.continuousOn.locallyIntegrableOn (openStrip a b).isOpen.measurableSet)
    ((hc.mono openStrip_subset).locallyIntegrableOn (openStrip a b).isOpen.measurableSet) _).mpr
      (NormalMetric.weak_time open_strip h)

theorem smooth_weak_dx {g : ℝ × Space → ℂ} (hg : ContDiffOn ℝ ∞ g (strip a b)) (i : Fin 3)
    (hc : ContinuousOn (dx g i) (strip a b)) :
    HasWeakDeriv volume (openStrip a b) [direction (d := 3) i.succ] g (dx g i) := by
  have h := hg.mono openStrip_subset
  exact (weakDeriv_iff (h.continuousOn.locallyIntegrableOn (openStrip a b).isOpen.measurableSet)
    ((hc.mono openStrip_subset).locallyIntegrableOn (openStrip a b).isOpen.measurableSet) _).mpr
      (NormalMetric.weak_dx open_strip h i)

/-- Convergence of smooth functions on the closed strip and of their partial derivatives on the
cylinders gives interior convergence in `H¹(dt dx)`, and identifies the weak partials. -/
theorem H1Limit.of_cylinder (hab : a < b) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (strip a b))
    (h : CylinderLimit a b f u) (h₀ : CylinderLimit a b (fun j => timeD a b (f j)) P₀)
    (h₁ : ∀ i, CylinderLimit a b (fun j => dx (f j) i) (P i)) :
    H1Limit a b f u (Fin.cases P₀ P) := by
  have hp (j : ℕ) : ContDiffOn ℝ ∞ (f j) (part a b univ) := (hf j).mono inter_subset_left
  have c₀ (j : ℕ) : ContinuousOn (timeD a b (f j)) (strip a b) :=
    (smooth_timeD hab isOpen_univ (hp j)).continuousOn.mono fun p hp => ⟨hp,mem_univ p⟩
  have c₁ (i : Fin 3) (j : ℕ) : ContinuousOn (dx (f j) i) (strip a b) :=
    (smooth_dx hab isOpen_univ (hp j) i).continuousOn.mono fun p hp => ⟨hp,mem_univ p⟩
  have hi {g : ℕ → ℝ × Space → ℂ} {v : ℝ × Space → ℂ} (h : CylinderLimit a b g v) {c d : ℝ}
      (r : ℝ) (hc : a < c) (hd : d < b) : Tendsto (fun j => eLpNorm (fun p => g j p - v p) 2
        (volume.restrict (Icc c d ×ˢ ball 0 r))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.limit r) (fun _ => zero_le)
      fun j => eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
        (prod_mono (Icc_subset_Icc hc.le hd.le) Subset.rfl))
  have ho {c d : ℝ} {r : ℝ} (hc : a < c) (hd : d < b) :
      Icc c d ×ˢ ball (0 : Space) r ⊆ openStrip a b :=
    prod_mono (fun t ht => ⟨hc.trans_le ht.1,ht.2.trans_lt hd⟩) (subset_univ _)
  have hdiff (j : ℕ) {p : ℝ × Space} (hp : p ∈ openStrip a b) : DifferentiableAt ℝ (f j) p :=
    NormalMetric.interior_differentiable ((hf j).mono openStrip_subset) hp
  refine ⟨fun i => ?_,fun c d r hc hd => hi h r hc hd,fun i c d r hc hd => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · exact h.weak h₀ (fun j => (hf j).continuousOn) c₀ fun j => smooth_weak_time (hf j) (c₀ j)
    · exact h.weak (h₁ k) (fun j => (hf j).continuousOn) (c₁ k) fun j =>
        smooth_weak_dx (hf j) k (c₁ k j)
  · refine Fin.cases ?_ (fun k => ?_) i
    · refine (hi h₀ r hc hd).congr fun j => eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (cylinder_measurable c d r)] with p hp
      rw [← interior_timeD open_strip (ho hc hd hp) (hdiff j (ho hc hd hp))]
      rfl
    · refine (hi (h₁ k) r hc hd).congr fun j => eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (cylinder_measurable c d r)] with p hp
      rw [← interior_dx open_strip (ho hc hd hp) (hdiff j (ho hc hd hp)) k]
      rfl

end Interior
end Curvature.ProductSlab
