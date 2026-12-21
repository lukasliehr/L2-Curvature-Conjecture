import Curvature.Registration.ReferenceExtension.Gluing
import Curvature.Registration.SmallGraph.Past
import Curvature.Geometry.Temporal.Orientation.Regularity

/-!
# The oriented metric and identity reference chart

Part 6, `st:registration:reference-extension`. The open submanifold
carries the extended metric with future time axis. To use its identity
chart in a registration setting, any point supplies the total inverse
off the chart. The metric and orientation also exist on the empty set.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.ReferenceExtension

open Scalar (Target)
open Sobolev (axis)
open SmallGraph
local notation "I" => 𝓘(ℝ,Target)

variable {Q E : Set Target} {G : Target → Chart.Form Target} (A : ReferenceExtension Q E G)

def field : BilinearField I A.V := fun q => A.B q.val

theorem coefficients (p : A.V) :
    EqOn (Atlas.coefficients (chartAt Target p) A.field) A.B A.V :=
  fun x hx => IdentityChart.coefficients_eq p A.field ⟨x,hx⟩

theorem smooth_metric : SmoothMetric I A.field := by
  refine ⟨fun p => A.metric.symm _ p.property,
    fun p => (A.metric.invertible _ p.property).injective,?_⟩
  intro p q _ i j
  refine ⟨A.V,_,A.V.isOpen,p.property,
    (A.metric.smooth.clm_apply (contDiffOn_const (c := finBasis ℝ Target i))).clm_apply
      (contDiffOn_const (c := finBasis ℝ Target j)),?_⟩
  intro x hx
  have he := (chartMetric_eq_coefficients A.field q
    (show x ∈ (chartAt Target q).target by rw [IdentityChart.target]; exact hx.2)).trans
    (A.coefficients q hx.2)
  dsimp only
  rw [he]

theorem lorentzian : IsLorentzian I A.field := by
  refine ⟨A.smooth_metric,by simp,fun q => ?_⟩
  obtain ⟨b,hb⟩ := A.frame q.val q.property
  let e := finCongr (show 4 = finrank ℝ Target by simp)
  have he : e 0 = ⟨0,by simp⟩ := rfl
  refine ⟨b.reindex e,fun i j => ?_⟩
  change (A.B q.val).toBilinForm (b.reindex e i) (b.reindex e j) = _
  rw [Basis.reindex_apply,Basis.reindex_apply,hb]
  simp only [e.symm.injective.eq_iff,Equiv.symm_apply_eq,he]

private theorem constant_smooth (p : A.V) (v : Target) :
    ContMDiffOn I (I).tangent ∞
      (fun q : A.V => (⟨q,v⟩ : TangentBundle I A.V)) univ := by
  have hc := Coarea.TemporalSlab.constant_field_smooth («I» := I) p v
  rw [Past.ambient_source] at hc
  refine hc.congr (fun q _ => ?_)
  have he : (chartD I p q).inverse v = v := by
    have hq : q ∈ (extChartAt I p).source := by rw [Past.ambient_source]; trivial
    exact (Past.ambient_chartD p q _).symm.trans
      ((chartD_invertible I hq).self_apply_inverse _)
  rw [he]

def orientation : DivCurl.TimeOrientation I A.field where
  future q v := A.B q.val v v < 0 ∧ A.B q.val v (axis 0) < 0
  local_reference p :=
    ⟨univ,fun _ => axis 0,isOpen_univ,mem_univ _,A.constant_smooth p (axis 0),
      fun q _ => ⟨A.time _ q.property,fun _ => Iff.rfl⟩⟩

theorem future (q : A.V) : A.orientation.future q (axis 0) :=
  ⟨A.time _ q.property,A.time _ q.property⟩

theorem orientation_agrees (q : A.V) (ht : q.val 0 ≤ 0) (v : Target) :
    A.orientation.future q v ↔ G q.val v v < 0 ∧ G q.val v (axis 0) < 0 := by
  change A.B q.val v v < 0 ∧ A.B q.val v (axis 0) < 0 ↔ _
  rw [A.agrees (show q.val ∈ _ from ⟨q.property,ht⟩)]

theorem ricci (q : A.V) (ht : q.val 0 < 0) (u v : TangentSpace I q) :
    A.smooth_metric.ricciValue q u v = 0 := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) q
  have hh : Atlas.coefficients (chartAt Target q) A.field =ᶠ[𝓝 q.val] A.B :=
    (A.coefficients q).eventuallyEq_of_mem (A.V.isOpen.mem_nhds q.property)
  rw [Bochner.ricci_inChart A.smooth_metric hχ (mem_chart_source _ _)]
  rw [show chartAt Target q q = q.val from rfl,ricci_eq hh,A.vacuum _ q.property ht]
  rfl

def reference (p : A.V) : Reference A.V where
  g := A.field
  metric := A.lorentzian
  o := A.orientation
  y := chartAt Target p
  chart := chart_mem_maximalAtlas p
  future q hq := by rw [IdentityChart.inverse]; exact A.future q
  space := by
    intro x hx
    rw [IdentityChart.target] at hx
    rw [A.coefficients p hx]
    exact A.space x hx
  vacuum := by
    intro x hx ht
    rw [IdentityChart.target] at hx
    rw [ricci_eq ((A.coefficients p).eventuallyEq_of_mem (A.V.isOpen.mem_nhds hx))]
    exact A.vacuum x hx ht

theorem reference_target (p : A.V) : (A.reference p).V = (A.V : Set Target) :=
  IdentityChart.target p

theorem reference_agrees (p : A.V) : EqOn (A.reference p).G A.B A.V := A.coefficients p

theorem reference_past (p : A.V) :
    EqOn (A.reference p).G G ((A.V : Set Target) ∩ {y | y 0 ≤ 0}) :=
  fun _ hx => (A.reference_agrees p hx.1).trans (A.agrees hx)

end Curvature.Registration.ReferenceExtension
