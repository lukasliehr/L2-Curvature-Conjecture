import Curvature.Einstein.Cap.Match
import Curvature.Geometry.Current.Divergence
import Curvature.Geometry.ObserverTensor

/-!
# Time orientation of a local isometry at a face

A single future vector and its future image determine preservation of
the cones at the base point. The strict comparison of local timelike
reference fields then persists on a relatively open neighborhood.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.TimeOrientation

open Registration (IsometryOn)

variable {E F H K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {g : BilinearField I M}
    {h : BilinearField J P} {p : M} {w v Y : TangentSpace I p}

private theorem perpendicular (hg : IsLorentzian I g) (ht : Timelike g Y)
    (hv : g p v Y = 0) : 0 ≤ g p v v := by
  by_cases hn : v = 0
  · rw [hn,map_zero]
  let r := Real.sqrt (-g p Y Y)
  have he : r^2 = -g p Y Y := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ht)).ne'
  have hu : g p (r⁻¹ • Y) (r⁻¹ • Y) = -1 := by
    rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      show g p Y Y = -(r^2) by rw [he,neg_neg]]
    field_simp
  have H := hg.observer_positive hu hn
  rw [Observer.form_apply] at H
  change 0 < g p v v + 2 * g p v (r⁻¹ • Y) * g p v (r⁻¹ • Y) at H
  rw [map_smul,hv,smul_zero,mul_zero,add_zero] at H
  exact H.le

private theorem pair_neg (hg : IsLorentzian I g) (ht : Timelike g Y)
    (hv : Timelike g v) (hw : Timelike g w)
    (hv' : g p v Y < 0) (hw' : g p w Y < 0) : g p v w < 0 := by
  let a := -g p v Y
  let b := -g p w Y
  have ha : 0 < a := neg_pos.mpr hv'
  have hb : 0 < b := neg_pos.mpr hw'
  let Q := b • v - a • w
  have hQ : g p Q Y = 0 := by
    unfold Q a b
    rw [map_sub (g p),map_smul (g p),map_smul (g p),sub_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul]
    ring
  by_contra! hvs
  have hvQ : g p v Q < 0 := by
    unfold Q
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hb hv).trans_le (mul_nonneg ha.le hvs))
  have hwQ : 0 < g p w Q := by
    unfold Q
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hg.symm p w v]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg ha hw).trans_le (mul_nonneg hb.le hvs))
  apply (perpendicular hg ht hQ).not_gt
  change g p (b • v - a • w) Q < 0
  rw [map_sub (g p),map_smul (g p),map_smul (g p),sub_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hb hvQ).trans (mul_pos ha hwQ))

variable [IsManifold I ∞ M] [IsManifold J ∞ P] {o : TimeOrientation I g}
    {o' : TimeOrientation J h} {f : M → P} {U : Set M}

theorem future_iff_reference (hg : IsLorentzian I g) (hw : o.future p w)
    (v : TangentSpace I p) : o.future p v ↔ Timelike g v ∧ g p v w < 0 := by
  obtain ⟨_,Z,_,hp,_,H⟩ := o.local_reference p
  obtain ⟨hz,he⟩ := H p hp
  obtain ⟨ht,hw'⟩ := (he w).mp hw
  rw [he]
  refine and_congr_right fun hv => ⟨fun h => pair_neg hg hz hv ht h hw',
    fun h => pair_neg hg ht hv hz h ?_⟩
  rwa [hg.symm p (Z p) w]

theorem transport_at (hg : IsLorentzian I g) (hh : IsLorentzian J h)
    (hf : IsometryOn I J g h U f) (hp : p ∈ U) (hw : o.future p w)
    (hw' : o'.future (f p) (mfderiv I J f p w)) (v : TangentSpace I p) :
    o.future p v ↔ o'.future (f p) (mfderiv I J f p v) := by
  rw [future_iff_reference hg hw,future_iff_reference hh hw',Timelike,Timelike,
    hf.metric _ hp v v,hf.metric _ hp v w]

omit [FiniteDimensional ℝ E] in
private theorem entry_continuous {Z : ∀ z, TangentSpace I z}
    (hZ : MDifferentiableAt I I.tangent (fun z => Bundle.TotalSpace.mk' E z (Z z)) p) :
    ContinuousAt (fun z => chartD I p z (Z z)) p := by
  have h₀ := mem_extChartAt_source (I := I) p
  have ht : Tendsto (extChartAt I p) (𝓝 p) (𝓝[(extChartAt I p).target] (extChartAt I p p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt' h₀,
      Filter.Eventually.mono (extChartAt_source_mem_nhds' h₀) fun _ hz => (extChartAt I p).map_source hz⟩
  have hc : ContinuousAt (vectorEntry I p Z ∘ extChartAt I p) p :=
    (Current.vector_entry_diff hZ).continuousWithinAt.tendsto.comp ht
  apply hc.congr
  filter_upwards [extChartAt_source_mem_nhds' h₀] with z hz using vectorEntry_apply hz Z

omit [FiniteDimensional ℝ E] in
private theorem pairing_continuous (hh : IsLorentzian J h) (hf : IsometryOn I J g h U f)
    (hp : p ∈ U) {Z : ∀ z, TangentSpace I z} {Z' : ∀ z, TangentSpace J z}
    (hZ : MDifferentiableAt I I.tangent (fun z => Bundle.TotalSpace.mk' E z (Z z)) p)
    (hZ' : MDifferentiableAt J J.tangent (fun z => Bundle.TotalSpace.mk' F z (Z' z)) (f p)) :
    ContinuousAt (fun z => h (f z) (mfderiv I J f z (Z z)) (Z' (f z))) p := by
  have h₀ := mem_extChartAt_source (I := I) p
  have h₁ := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,W,hr⟩ := hf.extensions p hp p (f p) h₀ h₁
  obtain ⟨G,V,hG⟩ := hh.toSmoothMetric.local_extension (f p) (f p) h₁
  have hfc := (hf.differentiable hp).continuousAt
  have hα := continuousAt_extChartAt' h₀
  have hβ := (continuousAt_extChartAt' h₁).comp hfc
  have hc := ((hr.smooth.continuousOn_fderiv_of_isOpen hr.isOpen (by simp)).continuousAt
    (hr.isOpen.mem_nhds hr.mem)).comp hα
  have hm := ((hG.metric.smooth.continuousOn.continuousAt
    (hG.metric.isOpen.mem_nhds hG.mem)).comp (continuousAt_extChartAt' h₁)).comp hfc
  apply ((hm.clm_apply (hc.clm_apply (entry_continuous hZ))).clm_apply
    ((entry_continuous hZ').comp hfc)).congr
  filter_upwards [hf.openSet.mem_nhds hp,extChartAt_source_mem_nhds' h₀,
    hα.preimage_mem_nhds (hr.isOpen.mem_nhds hr.mem),
    hβ.preimage_mem_nhds (hG.metric.isOpen.mem_nhds hG.mem)] with z hz hz₀ hw hv
  simp only [Function.comp_apply]
  rw [hr.deriv hz₀ hw (hf.differentiable hz),hG.eval (hr.mapsTo z hz₀ hw) hv]

theorem transport_near (hg : IsLorentzian I g) (hh : IsLorentzian J h)
    (hf : IsometryOn I J g h U f) (hp : p ∈ U) (hw : o.future p w)
    (hw' : o'.future (f p) (mfderiv I J f p w)) :
    ∀ᶠ z in 𝓝 p, ∀ v, o.future z v ↔ o'.future (f z) (mfderiv I J f z v) := by
  obtain ⟨V,Z,hV,hpV,hZ,H⟩ := o.local_reference p
  obtain ⟨W,Y,hW,hpW,hY,H'⟩ := o'.local_reference (f p)
  have hz : ∀ z ∈ V, o.future z (Z z) := fun z h =>
    ((H z h).2 _).mpr ⟨(H z h).1,(H z h).1⟩
  have hc := pairing_continuous hh hf hp
    ((hZ.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp))
  have hn := (((H' _ hpW).2 _).mp ((transport_at hg hh hf hp hw hw' _).mp (hz _ hpV))).2
  filter_upwards [hf.openSet.mem_nhds hp,hV.mem_nhds hpV,
    (hf.differentiable hp).continuousAt.preimage_mem_nhds (hW.mem_nhds hpW),
    hc.eventually (gt_mem_nhds hn)] with z hzu hzv hzw hlt
  apply transport_at hg hh hf hzu (hz z hzv)
  exact ((H' _ hzw).2 _).mpr ⟨by rw [Timelike,← hf.metric _ hzu]; exact (H z hzv).1,hlt⟩

end Curvature.DivCurl.TimeOrientation
