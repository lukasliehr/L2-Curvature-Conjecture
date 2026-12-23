import Curvature.ProductSlab.Completed.Solutions

/-!
# Restriction of the completed waves to subwindows

Theorem `st:restart:completed-wave:evolution` (3), restrictions. The restriction of a completed wave
to a closed subinterval of positive length is the completed wave there with the restricted source
and with the actual pair at any time as its datum. The chart data on the subinterval have the same
constants, so all bounds hold there with the same constants. The source norms do not increase.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Energy Graph Square ofFunction ofFunction_apply)
open Wave.Normal

variable {S : ℝ} {D : Data S} {V W : Window S} (h : Icc V.a V.b ⊆ Icc W.a W.b) {Λ K ε M η : ℝ}

section Curves

variable {a b a' b' : ℝ} {u v : ℝ → Space → ℂ}

theorem Joint.restrict (hs : Icc a' b' ⊆ Icc a b) {f : ℝ × Space → ℂ} (hf : Joint a b u f) :
    Joint a' b' u f :=
  ⟨hf.measurable,ae_mono (Measure.restrict_mono hs le_rfl) hf.slices⟩

theorem SourceCurve.restrict (hs : Icc a' b' ⊆ Icc a b) (hu : SourceCurve a b u) :
    SourceCurve a' b' u :=
  ⟨hu.joint.imp fun _ hf => hf.restrict hs,fun r =>
    (lintegral_mono_set hs).trans_lt (hu.finite r)⟩

theorem LocalCurve.restrict (hs : Icc a' b' ⊆ Icc a b) (hu : LocalCurve a b u) :
    LocalCurve a' b' u :=
  ⟨hu.joint.imp fun _ hf => hf.restrict hs,fun t ht => hu.memLp t (hs ht),fun r t ht =>
    (hu.tendsto r t (hs ht)).mono_left (nhdsWithin_mono _ hs)⟩

theorem sub_window (h : a' < b') (hs : Icc a' b' ⊆ Icc a b) : TimeMap a' b' a b 0 1 :=
  ⟨h,one_mul 1,fun q hq => by simpa using hs hq⟩

theorem sub_strip (h : a' < b') (hs : Icc a' b' ⊆ Icc a b) :
    ∀ q ∈ openStrip a' b', tau 0 1 q ∈ openStrip a b := fun q hq => by
  have h₁ := (hs (left_mem_Icc.mpr h.le)).1
  have h₂ := (hs (right_mem_Icc.mpr h.le)).2
  have hq' : a' < q.1 ∧ q.1 < b' := hq.1
  refine ⟨?_,mem_univ _⟩
  change a < 0 + 1 * q.1 ∧ 0 + 1 * q.1 < b
  constructor <;> linarith [hq'.1,hq'.2]

/-- The distribution of a curve restricts to the distribution of the restricted curve. -/
theorem pull_strip (h : a' < b') (hs : Icc a' b' ⊆ Icc a b) (hu : SourceCurve a b u) :
    pullDist (sub_window h hs).sign (sub_strip h hs) (stripDist a b u) = stripDist a' b' u := by
  obtain ⟨f,hf⟩ := hu.joint
  have hi := hu.locally hf
  have hi' := (hu.restrict hs).locally (hf.restrict hs)
  ext ψ
  rw [pullDist_apply,stripDist_eq hf hi,stripDist_eq (hf.restrict hs) hi',
    ofFunction_apply (hi.mono_set openStrip_subset),
    ofFunction_apply (hi'.mono_set openStrip_subset)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz : tau (-(1 * 0)) 1 z = z := by simp [tau]
  change barTest _ _ ψ z • f z = ψ z • f z
  rw [barTest_apply,hz]

/-- The wave equation only depends on the classes of the slices. -/
theorem WaveEquation.congr_curves {Λ : ℝ} {N : NormalMetric a b Λ} {φ φ' w w' F F' : ℝ → Space → ℂ}
    (e : WaveEquation N φ w F) (hφ : SourceCurve a b φ) (hw : LocalCurve a b w)
    (hF : SourceCurve a b F) (h₁ : ∀ᵐ t ∂stripTime a b, φ t =ᵐ[volume] φ' t)
    (h₂ : ∀ᵐ t ∂stripTime a b, w t =ᵐ[volume] w' t)
    (h₃ : ∀ᵐ t ∂stripTime a b, F t =ᵐ[volume] F' t) : WaveEquation N φ' w' F' := by
  obtain ⟨f,hf⟩ := hφ.joint
  obtain ⟨p,hp⟩ := hF.joint
  have hv := hw.smul N.smooth_n.continuousOn
  obtain ⟨g,hg⟩ := hv.joint
  have e₁ := stripDist_congr hf (hφ.locally hf) h₁
  have e₂ := stripDist_congr hg (hv.locally hg) (v := fun t x => N.n (t,x) • w' t x) (by
    filter_upwards [h₂] with t ht
    filter_upwards [ht] with x hx
    rw [hx])
  exact ⟨by rw [← e₁,← e₂,e.time],by rw [← e₁,← stripDist_congr hp (hF.locally hp) h₃,e.box]⟩

theorem normal_ext {Λ : ℝ} {N N' : NormalMetric a b Λ} (hn : N.n = N'.n) (hg : N.g = N'.g) :
    N = N' := by
  cases N
  cases N'
  cases hn
  cases hg
  rfl

/-- The wave equation restricts to closed subintervals of positive length. -/
theorem WaveEquation.restrict {Λ : ℝ} {N : NormalMetric a b Λ} {N' : NormalMetric a' b' Λ}
    (hs : Icc a' b' ⊆ Icc a b) (hn : N'.n = N.n) (hg : N'.g = N.g) {φ w F : ℝ → Space → ℂ}
    (e : WaveEquation N φ w F) (hφ : SourceCurve a b φ) (hw : LocalCurve a b w)
    (hF : SourceCurve a b F) : WaveEquation N' φ w F := by
  have h := N'.lt
  have hz (z : ℝ × Space) : tau 0 1 z = z := by simp [tau]
  have hN : N' = N.pull (sub_window h hs) := normal_ext
    (hn.trans (funext fun z => (congrArg N.n (hz z)).symm))
    (hg.trans (funext fun z => (congrArg N.g (hz z)).symm))
  constructor
  · rw [← pull_strip h hs hφ,pull_time,one_smul,e.time,
      pull_strip h hs (hw.smul N.smooth_n.continuousOn).source,hn]
  · rw [← pull_strip h hs hφ,← pull_strip h hs hF,← e.box,hN]
    exact N.pull_box (sub_window h hs) strip_sub strip_sub (sub_strip h hs) _

end Curves

/-- The restriction of a path to a subwindow. -/
def pathCut {X : Type*} [TopologicalSpace X] (y : C(Icc W.a W.b, X)) : C(Icc V.a V.b, X) :=
  y.comp ⟨inclusion h,continuous_inclusion h⟩

@[simp] theorem pathCut_apply {X : Type*} [TopologicalSpace X] (y : C(Icc W.a W.b, X))
    (t : Icc V.a V.b) : pathCut h y t = y (inclusion h t) := rfl

/-- The restriction of a source in `L¹(I;L²(dx))`. -/
def sumCut (F : SumForcing W.a W.b) : SumForcing V.a V.b :=
  ((Lp.memLp F).mono_measure (Measure.restrict_mono h le_rfl)).toLp F

/-- The restriction of a source in `L²(I;Ḣ¹)`. -/
def homCut (F : HomForcing W.a W.b) : HomForcing V.a V.b :=
  ((Lp.memLp F).mono_measure (Measure.restrict_mono h le_rfl)).toLp F

theorem sumCut_ae (F : SumForcing W.a W.b) : sumCut h F =ᵐ[stripTime V.a V.b] F :=
  MemLp.coeFn_toLp _

theorem homCut_ae (F : HomForcing W.a W.b) : homCut h F =ᵐ[stripTime V.a V.b] F :=
  MemLp.coeFn_toLp _

/-- The geometric source norms of the restrictions. -/
theorem source_cut (F₀ : SumForcing W.a W.b) (F : HomForcing W.a W.b) :
    D.sumNorm V (sumCut h F₀) ≤ D.sumNorm W F₀ ∧ D.homNorm V (homCut h F) ≤ D.homNorm W F ∧
      D.homTime V (homCut h F) ≤ D.homTime W F := by
  refine ⟨?_,?_,?_⟩
  · refine le_of_eq_of_le (lintegral_congr_ae ?_) (lintegral_mono_set h)
    filter_upwards [sumCut_ae h F₀] with t ht
    rw [ht]
  · refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr_ae ?_) (lintegral_mono_set h))
      (by norm_num)
    filter_upwards [homCut_ae h F] with t ht
    rw [ht]
  · refine le_of_eq_of_le (lintegral_congr_ae ?_) (lintegral_mono_set h)
    filter_upwards [homCut_ae h F] with t ht
    rw [ht]

theorem path_cut {X : Type*} [TopologicalSpace X] (y : C(Icc W.a W.b, X)) {t : ℝ}
    (ht : t ∈ Icc V.a V.b) : y (projIcc W.a W.b W.lt.le t) =
      pathCut h y (projIcc V.a V.b V.lt.le t) := by
  rw [pathCut_apply,projIcc_of_mem _ ht,projIcc_of_mem _ (h ht)]

section Waves

variable (hc : CommonChart D W Λ K ε M η)

/-- The restriction of a wave in `C(I;E₀)` is the wave on the subinterval with the restricted
source and with the actual pair at any time as datum. -/
theorem CommonChart.energy_restrict {F : SumForcing W.a W.b} {y : C(Icc W.a W.b, Energy)}
    (e : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
      fun t => F t) :
    WaveEquation (hc.restrict h).1.cut.normal (energyPosition V.lt.le (pathCut h y))
      (energyVelocity V.lt.le (pathCut h y)) (fun t => sumCut h F t) ∧
    ∀ (z : C(Icc V.a V.b, Energy)) (s : Icc V.a V.b),
      WaveEquation (hc.restrict h).1.cut.normal (energyPosition V.lt.le z)
        (energyVelocity V.lt.le z) (fun t => sumCut h F t) → z s = y (inclusion h s) →
      z = pathCut h y := by
  have hφ := (energyPosition_curve W.lt.le y).source
  have hw := energyVelocity_curve W.lt.le y
  have hF := sum_source F
  have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := V.a) (b := V.b))
  have e' : WaveEquation (hc.restrict h).1.cut.normal (energyPosition V.lt.le (pathCut h y))
      (energyVelocity V.lt.le (pathCut h y)) (fun t => sumCut h F t) := by
    refine (e.restrict (N' := (hc.restrict h).1.cut.normal) h rfl rfl hφ hw hF).congr_curves
      (hφ.restrict h) (hw.restrict h) (hF.restrict h) ?_ ?_ ?_
    · filter_upwards [hm] with t ht
      rw [energyPosition,energyPosition,path_cut h y ht]
    · filter_upwards [hm] with t ht
      rw [energyVelocity,energyVelocity,path_cut h y ht]
    · filter_upwards [sumCut_ae h F] with t ht
      rw [ht]
  exact ⟨e',fun z s ez hz => energy_unique ez e' (s := s) (hz.trans (pathCut_apply h y s).symm)⟩

/-- The restriction of a wave in `C(I;E_*)` is the wave on the subinterval with the restricted
source and with the actual pair at any time as datum. -/
theorem CommonChart.graph_restrict {F : HomForcing W.a W.b}
    {y : C(Icc W.a W.b, Graph (chartWeight η))}
    (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
      fun t => (F t).value) :
    WaveEquation (hc.restrict h).1.cut.normal (graphPosition V.lt.le (pathCut h y))
      (graphVelocity V.lt.le (pathCut h y)) (fun t => (homCut h F t).value) ∧
    ∀ (z : C(Icc V.a V.b, Graph (chartWeight η))) (s : Icc V.a V.b),
      WaveEquation (hc.restrict h).1.cut.normal (graphPosition V.lt.le z)
        (graphVelocity V.lt.le z) (fun t => (homCut h F t).value) → z s = y (inclusion h s) →
      z = pathCut h y := by
  have hφ := (graphPosition_curve W.lt.le y).source
  have hw := graphVelocity_curve W.lt.le y
  have hF := hom_source F
  have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := V.a) (b := V.b))
  have e' : WaveEquation (hc.restrict h).1.cut.normal (graphPosition V.lt.le (pathCut h y))
      (graphVelocity V.lt.le (pathCut h y)) (fun t => (homCut h F t).value) := by
    refine (e.restrict (N' := (hc.restrict h).1.cut.normal) h rfl rfl hφ hw hF).congr_curves
      (hφ.restrict h) (hw.restrict h) (hF.restrict h) ?_ ?_ ?_
    · filter_upwards [hm] with t ht
      rw [graphPosition,graphPosition,path_cut h y ht]
    · filter_upwards [hm] with t ht
      rw [graphVelocity,graphVelocity,path_cut h y ht]
    · filter_upwards [homCut_ae h F] with t ht
      rw [ht]
  exact ⟨e',fun z s ez hz => graph_unique ez e' (s := s) (hz.trans (pathCut_apply h y s).symm)⟩

end Waves
end Curvature.ProductSlab
