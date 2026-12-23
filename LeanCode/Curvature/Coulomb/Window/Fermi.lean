import Curvature.Connection.Setting.Basic
import Curvature.Geometry.Temporal.Along.Curve
import Curvature.Analysis.TimeDerivative
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Fermi transport

Lemma `st:coulomb:fermi-lemma`. Derivatives along a curve are taken within its parameter interval,
hence one sided at an included endpoint, and the manifold can have faces. A smooth extension of
the metric to an open chart gives the product rule for the pairing of two fields along the curve.
For the transport equation the pairings with `T` and then the mutual pairings have derivative zero.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.Fermi

open Chart
open Connection (Setting)
open Temporal (alongD alongCoords alongD_chart)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Set ℝ} {s : ℝ} {γ : ℝ → M}

/-- Differentiability within `J` of a curve and of a field along it, in the chart at `γ s`. -/
structure DiffAlong (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (Y : ∀ r, TangentSpace I (γ r))
    (J : Set ℝ) (s : ℝ) : Prop where
  continuous : ContinuousWithinAt γ J s
  curve : DifferentiableWithinAt ℝ (extChartAt I (γ s) ∘ γ) J s
  field : DifferentiableWithinAt ℝ (alongCoords I (γ s) γ Y) J s

/-- A curve with a field which is `C¹` in local trivializations is differentiable in charts. -/
theorem DiffAlong.of_smooth [IsManifold I 1 M] {Y : ∀ r, TangentSpace I (γ r)}
    (h : ContMDiffWithinAt 𝓘(ℝ,ℝ) I.tangent 1 (fun r => (⟨γ r,Y r⟩ : TangentBundle I M)) J s)
    (hs : s ∈ J) : DiffAlong I γ Y J s := by
  obtain ⟨hb,hf⟩ := Bundle.contMDiffWithinAt_totalSpace.mp h
  have hc : ContinuousWithinAt γ J s := hb.continuousWithinAt
  refine ⟨hc,?_,?_⟩
  · exact ((contMDiffWithinAt_iff_target.mp hb).2.contDiffWithinAt).differentiableWithinAt
      (by simp)
  · refine (hf.contDiffWithinAt.differentiableWithinAt (by simp)).congr_of_eventuallyEq_of_mem
      ?_ hs
    filter_upwards [hc.eventually ((chartAt H (γ s)).open_source.mem_nhds
      (mem_chart_source H (γ s)))] with r hr
    replace hr : γ r ∈ (chartAt H (γ s)).source := hr
    have hb : γ r ∈ (trivializationAt E (TangentSpace I) (γ s)).baseSet := by simpa using hr
    change chartD I (γ s) (γ r) (Y r) = _
    rw [← (trivializationAt E (TangentSpace I) (γ s)).continuousLinearMapAt_apply_of_mem ℝ hb,
      TangentBundle.continuousLinearMapAt_trivializationAt hr]
    rfl

/-- The velocity in the chart at the point. -/
theorem velocity_chart [IsManifold I 1 M] {v : TangentSpace I (γ s)}
    (h : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ J s ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivWithinAt (extChartAt I (γ s) ∘ γ) (chartD I (γ s) (γ s) v) J s := by
  have hc := (mdifferentiableAt_extChartAt (I := I)
    (mem_chart_source H (γ s))).hasMFDerivAt.comp_hasMFDerivWithinAt s h
  have hd : HasFDerivWithinAt (extChartAt I (γ s) ∘ γ)
      ((chartD I (γ s) (γ s)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) J s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
  refine hd.hasDerivWithinAt.congr_deriv ?_
  change chartD I (γ s) (γ s) ((1:ℝ) • v) = _
  rw [one_smul]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- The product rule for the metric along a curve, one sided at an included endpoint. -/
theorem metric_along (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hs : s ∈ J) (hu : UniqueDiffWithinAt ℝ J s) {X Y : ∀ r, TangentSpace I (γ r)}
    (hX : DiffAlong I γ X J s) (hY : DiffAlong I γ Y J s) :
    HasDerivWithinAt (fun r => g (γ r) (X r) (Y r))
      (g (γ s) (alongD hg γ X J s) (Y s) + g (γ s) (X s) (alongD hg γ Y J s)) J s := by
  let p := γ s
  obtain ⟨V,hV⟩ := hg.representative_spec p
  let G := hg.representative p
  let c := extChartAt I p ∘ γ
  let x := alongCoords I p γ X
  let y := alongCoords I p γ Y
  have hc := hX.curve.hasDerivWithinAt
  have hx := hX.field.hasDerivWithinAt
  have hy := hY.field.hasDerivWithinAt
  have hG : HasFDerivAt G (fderiv ℝ G (c s)) (c s) :=
    ((hV.metric.smooth.contDiffAt (hV.metric.isOpen.mem_nhds hV.mem)).differentiableAt
      (by simp)).hasFDerivAt
  have h₁ := ((hG.comp_hasDerivWithinAt s hc).clm_apply hx).clm_apply hy
  have he : (fun r => g (γ r) (X r) (Y r)) =ᶠ[𝓝[J] s] fun r => G (c r) (x r) (y r) := by
    filter_upwards [hX.continuous.eventually (extChartAt_source_mem_nhds (I := I) p),
      hX.curve.continuousWithinAt.eventually (hV.metric.isOpen.mem_nhds hV.mem)] with r hr hr'
    exact (hV.eval hr hr' _ _).symm
  refine (h₁.congr_of_eventuallyEq_of_mem he hs).congr_deriv ?_
  rw [← hV.eval hV.source hV.mem,← hV.eval hV.source hV.mem,
    alongD_chart hg ha hV hs hu hX.continuous hc hx,
    alongD_chart hg ha hV hs hu hX.continuous hc hy]
  have hq : fderiv ℝ G (c s) (derivWithin c J s) (x s) (y s) =
      G (c s) (christoffel G (c s) (derivWithin c J s) (x s)) (y s) +
        G (c s) (x s) (christoffel G (c s) (derivWithin c J s) (y s)) :=
    hV.metric.compatible hV.mem _ _ _
  change (fderiv ℝ G (c s) (derivWithin c J s) (x s) + G (c s) (derivWithin x J s)) (y s) +
    G (c s) (x s) (derivWithin y J s) =
      G (c s) (derivWithin x J s + christoffel G (c s) (derivWithin c J s) (x s)) (y s) +
        G (c s) (x s) (derivWithin y J s + christoffel G (c s) (derivWithin c J s) (y s))
  rw [_root_.add_apply,hq,map_add,map_add,_root_.add_apply]
  ring

/-- A smooth field on the manifold restricts to a curve. Its derivative along the curve is the
covariant derivative in the direction of the velocity. -/
theorem restrict (hg : SmoothMetric I g) {Z : ∀ p : M, TangentSpace I p} (hZ : SmoothField I Z)
    (hs : s ∈ J) (hu : UniqueDiffWithinAt ℝ J s) {v : TangentSpace I (γ s)}
    (h : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ J s ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    DiffAlong I γ (fun r => Z (γ r)) J s ∧
      alongD hg γ (fun r => Z (γ r)) J s = hg.vectorDerivative Z (γ s) v := by
  let p := γ s
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  obtain ⟨Y,U,A⟩ := hZ p p hp
  have hc := velocity_chart h
  have hY : HasFDerivAt Y (fderiv ℝ Y (extChartAt I p p)) (extChartAt I p p) :=
    ((A.smooth.contDiffAt (A.isOpen.mem_nhds A.mem)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivWithinAt (alongCoords I p γ fun r => Z (γ r))
      (fderiv ℝ Y (extChartAt I p p) (chartD I p p v)) J s := by
    refine (hY.comp_hasDerivWithinAt s hc).congr_of_eventuallyEq_of_mem ?_ hs
    filter_upwards [h.continuousWithinAt.eventually (extChartAt_source_mem_nhds (I := I) p),
      hc.continuousWithinAt.eventually (A.isOpen.mem_nhds A.mem)] with r hr hr'
    exact (A.eval hr hr').symm
  refine ⟨⟨h.continuousWithinAt,hc.differentiableWithinAt,hd.differentiableWithinAt⟩,?_⟩
  refine Eq.trans ?_ (A.vectorDerivativeInChart_apply hp (hg.representative p) v).symm
  change (chartD I p p).inverse (derivWithin (alongCoords I p γ fun r => Z (γ r)) J s +
    christoffel (hg.representative p) (extChartAt I p p)
      (derivWithin (extChartAt I p ∘ γ) J s) (alongCoords I p γ (fun r => Z (γ r)) s)) = _
  rw [hc.derivWithin hu,hd.derivWithin hu,A.eval hp A.mem]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A function with derivative zero within an interval is constant. -/
theorem constant {f : ℝ → ℝ} (hJ : J.OrdConnected)
    (h : ∀ r ∈ J, HasDerivWithinAt f 0 J r) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : f b = f a := by
  have h' := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le h (C := 0)
    (fun _ _ => by rw [norm_zero]) ha hb
  rw [zero_mul] at h'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

end Curvature.Coulomb.Fermi

namespace Curvature.Coulomb

open Connection (Setting)
open Temporal (alongD)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem manifold_one : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)

/-- The Fermi transport equation along a curve over an interval J. The curve and the fields are
continuous. If J has positive length they are `C¹` in local trivializations, the velocity is T
and `D_s ẽ_i = g(a,ẽ_i)T`, one sided at an included endpoint. -/
structure FermiCurve (C : Setting I g t) (J : Set ℝ) (γ : ℝ → M)
    (e : Fin 3 → ∀ r, TangentSpace I (γ r)) : Prop where
  interval : J.OrdConnected
  curve : ContinuousOn γ J
  fields : ∀ i, ContinuousOn (fun r => (⟨γ r,e i r⟩ : TangentBundle I M)) J
  regular : J.Nontrivial → ∀ i,
    ContMDiffOn 𝓘(ℝ,ℝ) I.tangent 1 (fun r => (⟨γ r,e i r⟩ : TangentBundle I M)) J
  velocity : J.Nontrivial → IsMIntegralCurveOn γ (normal I g t) J
  equation : J.Nontrivial → ∀ i, ∀ r ∈ J,
    alongD C.metric.toSmoothMetric γ (e i) J r =
      g (γ r) (C.acceleration (γ r)) (e i r) • normal I g t (γ r)

/-- The pairings of the transported fields with T and with each other keep their values. -/
theorem fermi_lemma {C : Setting I g t} {J : Set ℝ} {γ : ℝ → M}
    {e : Fin 3 → ∀ r, TangentSpace I (γ r)} (h : FermiCurve C J γ e) {s₀ : ℝ} (h₀ : s₀ ∈ J)
    (hT : ∀ i, g (γ s₀) (normal I g t (γ s₀)) (e i s₀) = 0)
    (hO : ∀ i j, g (γ s₀) (e i s₀) (e j s₀) = if i = j then 1 else 0) :
    ∀ s ∈ J, (∀ i, g (γ s) (normal I g t (γ s)) (e i s) = 0) ∧
      ∀ i j, g (γ s) (e i s) (e j s) = if i = j then 1 else 0 := by
  rcases J.subsingleton_or_nontrivial with hJ | hJ
  · intro s hs
    obtain rfl := hJ hs h₀
    exact ⟨hT,hO⟩
  haveI := manifold_one (I := I) (M := M)
  let hg := C.metric.toSmoothMetric
  have hu : UniqueDiffOn ℝ J := Time.uniqueDiff h.interval hJ
  have hn : normal I g t = C.e 0 := C.e_zero.symm
  have hZ : SmoothField I (normal I g t) := hn ▸ C.smooth 0
  have hTT (p : M) : g p (normal I g t p) (normal I g t p) = -1 := by
    rw [hn]
    exact C.gram p 0 0
  have hd (i : Fin 3) (r) (hr : r ∈ J) := Fermi.DiffAlong.of_smooth (h.regular hJ i r hr) hr
  have hN (r) (hr : r ∈ J) := Fermi.restrict hg hZ hr (hu r hr) (h.velocity hJ r hr)
  have h₁ (i : Fin 3) (r) (hr : r ∈ J) :
      HasDerivWithinAt (fun r => g (γ r) (normal I g t (γ r)) (e i r)) 0 J r := by
    refine (Fermi.metric_along hg C.atlas hr (hu r hr) (hN r hr).1 (hd i r hr)).congr_deriv ?_
    rw [(hN r hr).2,h.equation hJ i r hr,map_smul,smul_eq_mul,hTT]
    change g (γ r) (C.acceleration (γ r)) (e i r) + _ = 0
    ring
  have hT' (i : Fin 3) (r) (hr : r ∈ J) : g (γ r) (normal I g t (γ r)) (e i r) = 0 :=
    (Fermi.constant h.interval (h₁ i) h₀ hr).trans (hT i)
  refine fun s hs => ⟨fun i => hT' i s hs,fun i j => ?_⟩
  refine (Fermi.constant (f := fun r => g (γ r) (e i r) (e j r)) h.interval
    (fun r hr => ?_) h₀ hs).trans (hO i j)
  refine (Fermi.metric_along hg C.atlas hr (hu r hr) (hd i r hr) (hd j r hr)).congr_deriv ?_
  rw [h.equation hJ i r hr,h.equation hJ j r hr,map_smul,map_smul,smul_apply,hT' j r hr,
    hg.symm (γ r) (e i r),hT' i r hr,smul_zero,smul_zero,add_zero]

/-- For smooth fields on spacetime the equation `D_T ẽ_i = g(a,ẽ_i)T` restricts to every integral
curve of T. -/
theorem fermiCurve_of_fields (C : Setting I g t) {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ (normal I g t) J) {F : Fin 3 → ∀ p : M, TangentSpace I p}
    (hF : ∀ i, ContMDiff I I.tangent 1 fun p => (⟨p,F i p⟩ : TangentBundle I M))
    (hF' : ∀ i, SmoothField I (F i))
    (he : ∀ i, ∀ r ∈ J, C.metric.vectorDerivative (F i) (γ r) (normal I g t (γ r)) =
      g (γ r) (C.acceleration (γ r)) (F i (γ r)) • normal I g t (γ r))
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ J) : FermiCurve C J γ fun i r => F i (γ r) := by
  haveI := manifold_one (I := I) (M := M)
  have hr (i : Fin 3) : ContMDiffOn 𝓘(ℝ,ℝ) I.tangent 1
      (fun r => (⟨γ r,F i (γ r)⟩ : TangentBundle I M)) J := (hF i).comp_contMDiffOn hc
  refine ⟨hJ,hc.continuousOn,fun i => (hr i).continuousOn,fun _ => hr,fun _ => hγ,
    fun hn i r h => ?_⟩
  rw [(Fermi.restrict C.metric.toSmoothMetric (hF' i) h (Time.uniqueDiff hJ hn r h) (hγ r h)).2]
  exact he i r h

end Curvature.Coulomb
