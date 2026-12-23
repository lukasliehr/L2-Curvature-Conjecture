import Curvature.Strategy.PrefixInputs.Fields
import Curvature.Strategy.RowAgreement.Result
import Curvature.Strategy.Provisional.Ordinary.Qualitative

/-!
# Restriction of the transported charts to a prefix

For `st:fd152-4:prefix-inputs`. The charts of `[0,S]` start from time zero and follow the flow of
`nN`. On `[0,r]` the flow and the phases of the restricted fields are the same, so the same families
of diffeomorphisms are the charts of the prefix. The orientation, the comparison, the curvature
paths and the time maxima are inherited.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Bootstrap (ClassicalPath)
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label)
open Parabolic (spatialDeriv)
open RowAgreement (PrefixAgree)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S r Λ Λ' : ℝ} {T : TransportedDatum S} {T' : TransportedDatum r}

/-! ### The flow and the label maps -/

section Flow
variable (h : UniformDatum T Λ) (h' : UniformDatum T' Λ') (hA : PrefixAgree T T' r) (σ : Sign)
    {θ : Sphere} {t : ℝ} (ht : t ∈ Icc 0 r) (x : Space)
include hA ht

theorem UniformDatum.flow_agree : h.flow σ θ (t,x) = h'.flow σ θ (t,x) := by
  refine (h'.isFlow σ θ).unique x (fun t => h.flow σ θ (t,x)) ((h.isFlow σ θ).initial x)
    (fun s hs => ?_) ht
  have hd := (h.isFlow σ θ).solution x s ⟨hs.1,hs.2.trans hA.left⟩
  rw [hA.velocity_eq T'.pos σ θ (p := (s,h.flow σ θ (s,x))) hs] at hd
  exact hd.mono (Icc_subset_Icc_right hA.left)

theorem UniformDatum.back_agree : h.back σ θ (t,x) = h'.back σ θ (t,x) := by
  have h₁ := h.flow_agree h' hA σ (θ := θ) ht (h.back σ θ (t,x))
  rw [(h.isFlow σ θ).right t ⟨ht.1,ht.2.trans hA.left⟩] at h₁
  exact ((congrArg (fun z => h'.back σ θ (t,z)) h₁).trans ((h'.isFlow σ θ).left t ht _)).symm

omit ht in
theorem graphLabels_agree (a : AngularBasis θ) : graphLabels T σ a x = graphLabels T' σ a x :=
  Prod.ext (hA.phase σ 0 ⟨le_rfl,hA.nonneg⟩ x θ) rfl

theorem angularLabels_agree (a : AngularBasis θ) :
    angularLabels T σ a (t,x) = angularLabels T' σ a (t,x) := by
  have he : NormalData.slice (fun q => T.v σ (q.1,q.2.1) q.2.2) t =
      NormalData.slice (fun q => T'.v σ (q.1,q.2.1) q.2.2) t :=
    funext fun q => hA.phase σ t ht q.1 q.2
  refine congrArg (label a).symm ?_
  rw [Ψ,Ψ]
  exact congrArg (fun f => phaseMap f θ x) he

end Flow

/-- The charts of the prefix are the ones of the whole interval. -/
def LabelCharts.cut {h : UniformDatum T Λ} (L : LabelCharts h) (h' : UniformDatum T' Λ')
    (hA : PrefixAgree T T' r) : LabelCharts h' where
  plane := L.plane
  round := L.round
  graph := L.graph
  angular := L.angular
  graph_symm σ θ t ht x := by
    rw [L.graph_symm σ θ t ⟨ht.1,ht.2.trans hA.left⟩ x,h.back_agree h' hA σ ht,
      graphLabels_agree hA]
  angular_symm σ θ t ht x := by
    rw [L.angular_symm σ θ t ⟨ht.1,ht.2.trans hA.left⟩ x,angularLabels_agree hA σ ht]

/-! ### Charts with the same map -/

namespace FaceChart
variable {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {C' : FaceChart T' σ θ} (hX : C.X = C'.X)
    (hA : PrefixAgree T T' r)
include hX

theorem face_agree (c : ℝ) : C.face c = C'.face c := by
  funext p
  exact congrArg (Prod.mk p.1) (congrFun hX _)

theorem tangent_agree : C.tangent = C'.tangent := by
  funext p i
  unfold tangent
  rw [hX]

include hA

theorem Comparison.cut {D : ℝ} (hC : C.Comparison D) : C'.Comparison D := fun t ht q w => by
  have hs : T.slab.slice (t,C'.X (t,q)) = T'.slab.slice (t,C'.X (t,q)) :=
    ((hA.phaseAgree T'.pos σ).slice_eq (p := (t,C'.X (t,q))) ht)
  have h := hC t ⟨ht.1,ht.2.trans hA.left⟩ q w
  rw [metric_apply] at h ⊢
  rw [hX] at h
  rwa [hs] at h

theorem Positive.cut {o : T.slab.Oriented} {o' : T'.slab.Oriented}
    (ho : ∀ p : Event, p.1 ∈ Icc 0 r → o.fibre p = o'.fibre p) (hC : C.Positive o) :
    C'.Positive o' := by
  rw [positive_iff] at hC ⊢
  intro q
  have h0 : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hA.nonneg⟩
  have h := hC q
  rw [hX,tangent_agree hX,hA.screenVolume_eq T'.pos σ θ (p := (0,C'.X (0,q))) h0 (ho _ h0)] at h
  exact h

omit hA in
theorem components_agree (c : ℝ) {k : ℕ} {F F' : SlotField k}
    (hF : ∀ p : Event, p.1 ∈ Icc 0 r → F p = F' p) {t : ℝ} (ht : t ∈ Icc 0 r) (y : R₂) :
    C.components c F (t,y) = C'.components c F' (t,y) := by
  unfold components
  rw [face_agree hX,tangent_agree hX,hF (C'.face c (t,y)) ht]

omit hX in
theorem path_cut {E : Type*} [NormedAddCommGroup E] {u u' : ℝ × R₂ → E}
    (hu : ∀ t ∈ Icc 0 r, ∀ y, u (t,y) = u' (t,y)) (H : ClassicalPath (s := S) u) :
    ClassicalPath (s := r) u' := by
  obtain ⟨v,hv,he⟩ := H
  refine ⟨fun t => v ⟨t.1,t.2.1,t.2.2.trans hA.left⟩,
    hv.comp (continuous_subtype_val.subtype_mk _),fun t => ?_⟩
  exact (he _).trans (.of_forall fun y => hu t.1 t.2 y)

theorem CurvaturePaths.cut {o : T.slab.Oriented} {o' : T'.slab.Oriented}
    (ho : ∀ p : Event, p.1 ∈ Icc 0 r → o.fibre p = o'.fibre p) {c : ℝ}
    (H : C.CurvaturePaths o c) : C'.CurvaturePaths o' c := by
  have h₀ := T'.pos
  refine ⟨path_cut hA (fun t ht y => components_agree hX c (fun p hp => ?_) ht y) H.alpha,
    path_cut hA (fun t ht y => components_agree hX c (fun p hp => ?_) ht y) H.beta,
    path_cut hA (fun t ht y => components_agree hX c (fun p hp => ?_) ht y) H.rho,
    path_cut hA (fun t ht y => components_agree hX c (fun p hp => ?_) ht y) H.sigma,
    path_cut hA (fun t ht y => components_agree hX c (fun p hp => ?_) ht y) H.betaBar⟩
  · exact hA.alphaField_eq h₀ σ θ hp
  · exact hA.betaField_eq h₀ σ θ hp
  · exact hA.rhoField_eq h₀ σ θ hp
  · exact hA.sigmaField_eq h₀ σ θ hp (ho p hp)
  · exact hA.betaBarField_eq h₀ σ θ hp

theorem maxNorm_cut (c : ℝ) {m m' : Event → ℝ}
    (hm : ∀ p : Event, p.1 ∈ Icc 0 r → m p = m' p) : C'.maxNorm c r m' ≤ C.maxNorm c S m := by
  refine le_trans (le_of_eq ?_) (C.maxNorm_mono c hA.left m)
  refine congrArg (fun f : R₂ → ℝ≥0∞ => eLpNorm f 2 volume) (funext fun y => ?_)
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [face_agree hX,hm (C'.face c (t,y)) ht]

/-- The sum of the five maximal norms does not increase. -/
theorem fiveMaxima_cut (c : ℝ) : C'.fiveMaxima c r ≤ C.fiveMaxima c S := by
  have h₀ := T'.pos
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact maxNorm_cut hX hA c fun p hp => hA.fieldLength_eq h₀ σ θ hp (hA.chi_eq h₀ σ θ hp)
  · exact maxNorm_cut hX hA c fun p hp => hA.fieldLength_eq h₀ σ θ hp (hA.zeta_eq h₀ σ θ hp)
  · exact maxNorm_cut hX hA c fun p hp =>
      hA.fieldLength_eq h₀ σ θ hp (hA.dTauField_eq h₀ σ θ hp)
  · exact maxNorm_cut hX hA c fun p hp =>
      hA.fieldLength_eq h₀ σ θ hp (hA.massField_eq h₀ σ θ hp)
  · exact maxNorm_cut hX hA c fun p hp =>
      hA.fieldLength_eq h₀ σ θ hp (hA.incomingField_eq h₀ σ θ hp)

end FaceChart

/-! ### The record -/

section Record
variable {h : UniformDatum T Λ} (L : LabelCharts h) (h' : UniformDatum T' Λ')
    (hA : PrefixAgree T T' r) (σ : Sign) (θ : Sphere)

theorem LabelCharts.cut_graph :
    (L.graphChart σ θ).X = ((L.cut h' hA).graphChart σ θ).X := rfl

theorem LabelCharts.cut_angular :
    (L.angularChart σ θ).X = ((L.cut h' hA).angularChart σ θ).X := rfl

/-- The qualitative record of the prefix with the charts of the whole interval. -/
def QualitativeRecord.cut {o : T.slab.Oriented} (R : QualitativeRecord h o) {o' : T'.slab.Oriented}
    (ho : ∀ p : Event, p.1 ∈ Icc 0 r → o.fibre p = o'.fibre p) : QualitativeRecord h' o' where
  toLabelCharts := R.toLabelCharts.cut h' hA
  positive σ θ := FaceChart.Positive.cut (R.toLabelCharts.cut_graph h' hA σ θ) hA ho
    (R.positive σ θ)
  comparison := by
    obtain ⟨D,H⟩ := R.comparison
    exact ⟨D,H.one,
      fun σ θ => (H.graph σ θ).cut (R.toLabelCharts.cut_graph h' hA σ θ) hA,
      fun σ θ => (H.angular σ θ).cut (R.toLabelCharts.cut_angular h' hA σ θ) hA,
      fun σ θ t ht => H.transition σ θ t ⟨ht.1,ht.2.trans hA.left⟩,
      fun σ θ t ht => H.transition_symm σ θ t ⟨ht.1,ht.2.trans hA.left⟩⟩
  paths σ θ c := FaceChart.CurvaturePaths.cut (R.toLabelCharts.cut_graph h' hA σ θ) hA ho
    (R.paths σ θ c)
  graph_finite σ θ c := (FaceChart.fiveMaxima_cut (R.toLabelCharts.cut_graph h' hA σ θ) hA
    c).trans_lt (R.graph_finite σ θ c)
  angular_finite σ θ c := (FaceChart.fiveMaxima_cut (R.toLabelCharts.cut_angular h' hA σ θ) hA
    c).trans_lt (R.angular_finite σ θ c)

end Record

namespace Inputs
variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z) (hr : r ∈ Ioc 0 S)

/-- The fields of the restricted inputs are the ones of the inputs. -/
theorem restrict_agree : PrefixAgree I.transported (I.restrict hr).transported r :=
  RowAgreement.agree_of_fields I.toGeometry (I.restrict hr).toGeometry hr.1 hr.2 le_rfl
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ _ => rfl

/-- The qualitative record of the inputs on a shorter prefix. -/
def Qualitative.cut {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ} (R : I.Qualitative hc)
    (hr : r ∈ Ioc 0 S) : (I.restrict hr).Qualitative (hc.cut hr) :=
  QualitativeRecord.cut _ (I.restrict_agree hr) R fun _ _ => rfl

/-- The charts and their inverses are the restrictions of the ones on the whole interval. -/
theorem Qualitative.cut_charts {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ}
    (R : I.Qualitative hc) (hr : r ∈ Ioc 0 S) :
    (R.cut hr).plane = R.plane ∧ (R.cut hr).round = R.round ∧ (R.cut hr).graph = R.graph ∧
      (R.cut hr).angular = R.angular := ⟨rfl,rfl,rfl,rfl⟩

end Inputs
end Curvature.Strategy.Provisional
