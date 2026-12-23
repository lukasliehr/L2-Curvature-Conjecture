import Curvature.Optical.MassiveShear.Prefix.Agreement

/-!
# Faces from Hodge settings over the same phase

For Theorem `st:fd115-2:massive`. A Hodge setting over closed data which carry the phase of the
geometry, on the level `u = v` with the positive root frame at time zero, is a face in the sense of
`st:a19-massive-shear:setting`. The chart and the frame are unchanged. The induced metrics, the
transport map of the frame, the spacetime volume, the planes at fixed times and the area measures
are those of the Hodge setting, since they use only values and derivatives on the closed slab.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology MatrixOrder Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Sharp (X)
open Sharp.Frame (basis)

local notation "ρ₀" => chartAt Space (0 : Space)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} {z : ℝ × X}

local notation "𝓧" => ClosedData.cylinder 0 S X

namespace Realizes

variable {d : ClosedData 0 S Space Space} (H : Realizes d G θ)
include H

/-- The normalized volume forms agree if the orientations do. -/
theorem volume_eq {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (o : d.Oriented)
    (ho : o.fibre p = G.o.fibre p) (hd : p ∈ d.domain) (hc : p ∈ (G.closed θ).domain) :
    (G.closed θ).volume (G.orientation θ) p hc = d.volume o p hd := by
  have h : (G.closed θ).flat p hc = d.flat p hd := by
    refine LinearEquiv.ext fun u => LinearMap.ext fun w => ?_
    rw [ClosedData.flat_apply,ClosedData.flat_apply,H.lapse p hp,H.slices _ hp]
    rfl
  rw [ClosedData.volume,ClosedData.volume,h,ho]
  rfl

/-- The second form of a transported chart in the fields of the phase. -/
theorem second_form {W : Set (ℝ × X)} {x : ℝ × X → Space} {u : ℝ} (P : Transported d W x u)
    (hz : z ∈ 𝓧) : P.second z = (G.slab.metric (P.Φ z)).bilinearComp
      ((G.slab.cov (P.Φ z) fun q => G.phase.L q θ).comp (P.ZIn ρ₀ z)) (P.ZIn ρ₀ z) := by
  change (d.metricIn ρ₀ (P.Φ z)).bilinearComp ((d.covIn ρ₀ (d.LIn ρ₀) (P.Φ z)).comp
    (P.ZIn ρ₀ z)) (P.ZIn ρ₀ z) = _
  rw [H.metric_eq (p := P.Φ z) hz.1,H.cov_eq (p := P.Φ z) hz.1 fun _ hq => H.LIn_eq hq]

end Realizes

/-- The Hodge setting lies over the level `u = v` of the phase at the angle `θ`, with the
orientation of the geometry and the positive root frame at time zero. -/
structure Carries (H : Hodge.Setting S Space Space) (G : Geometry S) (v : ℝ) (θ : Sphere) :
    Prop where
  data : Realizes H.d G θ
  label : H.label = -v
  orientation : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → H.o.fibre p = G.o.fibre p
  initial : ∀ y, Tensor.transition (H.e 0 y) basis = CFC.sqrt (H.gram (0,y))⁻¹

namespace Carries

variable {H : Hodge.Setting S Space Space} (h : Carries H G v θ)
include h

theorem transported : Transported (G.closed θ) univ H.x (-v) where
  isOpen := isOpen_univ
  continuous := H.P.continuous
  image _ _ := mem_univ _
  level z hz := ((h.data.phase (z.1,H.x z) hz.1.1).symm.trans (H.P.level z hz)).trans h.label
  smooth := H.P.smooth
  immersion := H.P.immersion
  velocity ρ hρ z hz hx := by
    have h₁ := H.P.velocity ρ hρ z hz hx
    have h₂ : H.d.V (z.1,H.x z) = (G.closed θ).V (z.1,H.x z) :=
      (h.data.V_eq (p := (z.1,H.x z)) hz.1.1).trans
        ((realizes_closed G θ).V_eq (p := (z.1,H.x z)) hz.1.1).symm
    rw [h.data.lapse (z.1,H.x z) hz.1.1,h₂] at h₁
    exact h₁

/-- The chart of the Hodge setting over the closed data of the geometry. -/
def chart : Chart G v θ where
  x := H.x
  P := h.transported
  whole := by
    have hs : {p ∈ (G.closed θ).domain | (G.closed θ).U p = -v} =
        {p ∈ H.d.domain | H.d.U p = H.label} := by
      ext p
      constructor
      · rintro ⟨hp,hu⟩
        exact ⟨h.data.domain hp.1.1,(h.data.phase p hp.1.1).trans (hu.trans h.label.symm)⟩
      · rintro ⟨hp,hu⟩
        exact ⟨⟨hp.1,mem_univ _⟩,((h.data.phase p hp.1.1).symm.trans hu).trans h.label⟩
    rw [hs]
    exact H.whole
  inverse := H.inverse

theorem chart_gamma (hz : z ∈ 𝓧) : h.chart.geometry.γ z = H.γ z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  change G.slab.h z.1 (H.x z) (H.Z z u) (H.Z z w) = H.d.ambient.h z.1 (H.x z) (H.Z z u) (H.Z z w)
  rw [h.data.slices _ hz.1]

theorem chart_A (hz : z ∈ 𝓧) : h.chart.geometry.A z = H.A z := by
  have h₁ : h.transported.second z = H.P.second z :=
    ((realizes_closed G θ).second_form h.transported hz).trans (h.data.second_form H.P hz).symm
  change (h.chart.geometry.γ z).inverse.comp (G.slab.n (H.Φ z) • h.transported.second z) =
    (H.γ z).inverse.comp (H.d.ambient.n (H.Φ z) • H.P.second z)
  rw [h.chart_gamma hz,h₁,h.data.lapse (H.Φ z) hz.1]

theorem parallel : Hodge.Parallel h.chart.geometry H.e where
  smooth := H.parallel.smooth
  ortho t ht y i j := by
    rw [h.chart_gamma (z := (t,y)) ⟨ht,mem_univ _⟩]
    exact H.parallel.ortho t ht y i j
  derivative t ht y i := by
    rw [h.chart_A (z := (t,y)) ⟨ht,mem_univ _⟩]
    exact H.parallel.derivative t ht y i

/-- The face of the geometry with the chart and the frame of the Hodge setting. -/
def face : Face G v θ where
  toChart := h.chart
  e := H.e
  parallel := h.parallel
  initial y := by
    have h₁ : h.chart.geometry.gram (0,y) = H.gram (0,y) :=
      congrArg (fun g => Curvature.Chart.gram g basis)
        (h.chart_gamma (z := (0,y)) ⟨left_mem_Icc.mpr G.pos.le,mem_univ _⟩)
    rw [h₁]
    exact h.initial y
  positive := H.positive
  oriented z hz := by
    have hp : (H.Φ z).1 ∈ Icc 0 S := hz.1
    have hT : (G.closed θ).T (H.Φ z) = H.d.T (H.Φ z) :=
      ((realizes_closed G θ).T_eq hp).trans (h.data.T_eq hp).symm
    have hV : (G.closed θ).V (H.Φ z) = H.d.V (H.Φ z) :=
      ((realizes_closed G θ).V_eq hp).trans (h.data.V_eq hp).symm
    have hv := h.data.volume_eq hp H.o (h.orientation _ hp) (H.mem hz) (h.chart.geometry.mem hz)
    change (G.closed θ).volume (G.orientation θ) (H.Φ z) (h.chart.geometry.mem hz)
      ![(G.closed θ).T (H.Φ z),(G.closed θ).V (H.Φ z),(0,H.Z z (H.e z.1 z.2 0)),
        (0,H.Z z (H.e z.1 z.2 1))] = 1
    rw [hv,hT,hV]
    exact H.oriented z hz

omit h in
private theorem plane_ext {P Q : Massive.Plane} (hg : P.g = Q.g) (he : P.e = Q.e) : P = Q := by
  cases P
  cases Q
  cases hg
  cases he
  rfl

/-- The planes at fixed times are those of the Hodge setting. -/
theorem face_plane (t : Time S) :
    Massive.atTime h.face.setting t = Massive.atTime H t :=
  plane_ext (funext fun _ => h.chart_gamma ⟨t.2,mem_univ _⟩) rfl

theorem face_J (hz : z ∈ 𝓧) : h.face.setting.J z = H.J z :=
  congrArg (fun g => √(Curvature.Chart.gram g basis).det) (h.chart_gamma hz)

theorem face_area {t : ℝ} (ht : t ∈ Icc 0 S) : h.face.setting.area t = H.area t :=
  congrArg (Measure.withDensity volume) (funext fun y =>
    congrArg ENNReal.ofReal (h.face_J (z := (t,y)) ⟨ht,mem_univ _⟩))

theorem face_areaSlab : CutTrace.areaSlab h.face.setting = CutTrace.areaSlab H := by
  have hs : Sharp.slab S = volume.restrict 𝓧 := by
    rw [ClosedData.cylinder,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  refine withDensity_congr_ae ?_
  rw [hs]
  exact ae_restrict_of_forall_mem (measurableSet_Icc.prod MeasurableSet.univ)
    fun z hz => congrArg ENNReal.ofReal (h.face_J hz)

end Carries

end Curvature.Optical.MassiveShear.Prefix
