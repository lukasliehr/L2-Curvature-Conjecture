import Curvature.LowReference.Development.Orientation
import Curvature.LowReference.Export.Phase

/-!
# Orientation on the full normalized product

Definition `st:fd180-6:export`, the listed fields. The export of a selected product of length one
keeps the spacetime, the metric and the full fibres with their inclusions. Its fields at
corresponding points are `τ = qs`, `T^q = qT`, `e_μ^q = s_μ e_μ`, `B_l^q = Q B_l Q` and
`v_σ^q = qσ u_σ`, its product is `X(qτ,x)` with the inverse `(q t̄,P)`, and in the labels x its leaf
metric is the old one at `qτ` and its second form is q times the old one. The bulk measure
`n dτ dμ` is the one of the forward clock, since both are the metric volume. For a signed datum of
sign q the forward cap is `(g♯,qk♯)`, so the cap of the export is `(g♯,k♯)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Connection (lower)
open Export
open Harmonic (X)
open Initial.Annulus (Parameters)
open Registration (Sharp.metric Sharp.second UnitPhase UnitSlab)
open Registration.UnitTime (domain sign zero)
open Restart.GraphSlab (interval)
open Strategy (Pair Sign)
open Terminal (InputChoices PreparedInput components)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1) (b : Bool)

/-- The fields of the export at corresponding points. The fibre at `τ` is the full old fibre at
`qτ`, with the subspace inclusion. -/
theorem exported_fields :
    (R.exported b).g = R.g ∧ (∀ q : R.M, (R.exported b).τ q = sign b * R.t q) ∧
    (∀ s, s ∈ (domain b).carrier ↔ sign b * s ∈ Icc (0:ℝ) 1) ∧
    (∀ s : domain b, range ((R.exported b).j s) = {q : R.M | R.t q = sign b * s.val}) ∧
    (∀ (μ : Fin 4) (q : R.M), (R.exported b).C.e μ q = frameSign b μ • R.slab.e μ q) ∧
    (∀ q : R.M, (R.exported b).T q = sign b • normal A₄ R.g R.t q) ∧
    (∀ q : R.M, (R.exported b).n q = R.slab.n q) ∧
    (∀ (q : R.M) v, (R.exported b).C.orientation.future q v ↔
      R.slab.o.future q (sign b • v)) ∧
    (∀ l (q : R.M), (R.exported b).potential.B l q =
      flip b * R.forwardPotential.B l q * flip b) ∧
    (∀ (a : Fin 3 × Pair) q,
      lower (R.forwardPotential.B a.1 q) a.2.val.1 a.2.val.2 = R.B a q) ∧
    ∀ σ θ (q : R.M), (R.exportedPhase b σ).u θ q = sign b * σ.val * R.spacePhases.u σ (q,θ) := by
  have hc := R.forward_maximal.space.slab.clock
  have h₁ (q : R.M) : normal A₄ R.g (R.signedClock b) q = sign b • normal A₄ R.g R.t q :=
    (R.toExport b).normal_eq hc q
  have h₂ (q : R.M) : lapse A₄ R.g (R.signedClock b) q = lapse A₄ R.g R.t q :=
    (R.toExport b).lapse_eq hc q
  refine ⟨rfl,fun _ => rfl,domain_iff b,fun s => ?_,R.exportSetting_frame b,h₁,h₂,
    changed_future R.forward_maximal (R.toExport b),fun _ _ => rfl,
    raised_entry R.potential.smooth,fun _ _ _ => rfl⟩
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    have h : sign b * R.t z.val = s.val := z.property
    exact ((sign_cancel b _).symm.trans (congrArg (sign b * ·) h) : R.t z.val = sign b * s.val)
  · intro h
    have h' : sign b * R.t q = s.val :=
      (congrArg (sign b * ·) (show R.t q = sign b * s.val from h)).trans (sign_cancel b _)
    exact ⟨⟨q,h'⟩,rfl⟩

/-- The spatial frame of the export is the old one in the listed order, and in the labels x it is
positively oriented at every time of `J_q`. -/
theorem exported_orientation :
    (∀ i : Fin 3, (R.exported b).C.e i.succ = R.slab.e i.succ) ∧
    ∀ s ∈ (domain b).carrier, ∀ x, 0 < (Coulomb.frameArray fun j =>
      Terminal.spatialFrame R.product j (sign b * s,x)).det :=
  ⟨fun i => funext fun q => signedFrame_spatial R.framed.frame b q i,
    fun s hs x => R.frame_positive ((domain_iff b s).mp hs) x⟩

/-- `Y(τ,x) = X(qτ,x)`. -/
theorem exported_point {s : ℝ} (hs : s ∈ (domain b).carrier) (x : X) :
    (R.exported b).Y (s,x) = R.F (sign b * s,x) := by
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  have H := R.export_physical b
  exact (R.export_maximal b).flow_unique (γ := fun u => (R.toExport b).labels R.F (u,x)) (zero b)
    ((R.export_physical b).slice (zero b) x) rfl (H.param.path_regular x)
    (fun _ hu => H.param.path_velocity hu x) ⟨s,hs⟩

/-- `Y ∘ F_q = X` on `[0,1] × ℝ³`, and the inverse of Y is `(q t̄,P)` with the forward labels P. -/
theorem exported_product :
    (∀ s ∈ Icc (0:ℝ) 1, ∀ x, (R.exported b).Y (coordinates b (s,x)) = R.F (s,x)) ∧
    ∀ q : R.M, (R.exported b).P q = R.labelMap q := by
  have hY (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : X) :
      (R.exported b).Y (sign b * s,x) = R.F (s,x) := by
    have h : sign b * s ∈ (domain b).carrier :=
      (domain_iff b _).mpr ((sign_cancel b s).symm ▸ hs)
    rw [R.exported_point b h,sign_cancel]
  refine ⟨hY,fun q => ?_⟩
  obtain ⟨hq,he⟩ := R.product_identities.1 q
  have h : sign b * R.t q ∈ (domain b).carrier :=
    (domain_iff b _).mpr ((sign_cancel b (R.t q)).symm ▸ hq)
  have h₁ := (R.exported b).product_left ⟨_,h⟩ (R.labelMap q)
  rw [hY _ hq] at h₁
  exact (congrArg (R.exported b).P he).symm.trans h₁

/-- The labels of the fibre at `τ`. -/
theorem exported_label (s : domain b) :
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    (R.exported b).label s = (R.export_physical b).slice s := by
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  exact Diffeomorph.ext fun x => Subtype.ext (R.exported_point b s.property x)

/-- In the labels the leaf metric at `τ` is the forward one at `qτ`, and the second form is q times
the forward one. -/
theorem exported_tensors (s : domain b) :
    inducedField S₃ S₃ ((R.exported b).label s) ((R.exported b).γ s) =
      R.development.product.metric (sign b * s.val) ∧
    inducedField S₃ S₃ ((R.exported b).label s) ((R.exported b).k s) =
      sign b • R.development.product.second R.development.space (sign b * s.val) := by
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  have H := R.export_physical b
  rw [R.exported_label b s]
  refine ⟨(H.slice_metric s).symm,(H.second_pullback s).symm.trans ?_⟩
  have hn : (fun x => normal A₄ R.g (R.signedClock b) (R.F (sign b * s.val,x))) =
      fun x => sign b • normal A₄ R.g R.t (R.F (sign b * s.val,x)) :=
    funext fun x => (R.toExport b).normal_eq R.forward_maximal.space.slab.clock _
  have hg := R.forward_maximal.metric.toSmoothMetric
  change Hypersurface.secondForm S₃ A₄ hg (fun x : X => R.F (sign b * s.val,x))
    (fun x => normal A₄ R.g (R.signedClock b) (R.F (sign b * s.val,x))) = _
  rw [hn]
  exact second_sign hg (sign_cases b) (fun x : X => R.F (sign b * s.val,x)) _

/-- The bulk measures of the two clocks agree. -/
theorem exported_volume : ((R.exported b).dV : @Measure R.M (borel R.M)) = R.slab.dM := by
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  letI : MeasurableSpace R.M := borel R.M
  haveI : BorelSpace R.M := ⟨rfl⟩
  exact (R.export_maximal b).spaceVolume_eq.trans R.forward_maximal.spaceVolume_eq.symm

end SelectedProduct

namespace SignedDatum

variable {q : SignedNumbers} (Y : SignedDatum A q)

/-- The forward cap in the labels x is `(g♯,qk♯)`. -/
theorem forward_cap (h : Y.Prepared P) :
    (Y.prepared h).metric = Sharp.metric Y.datum ∧
      (Y.prepared h).second = Y.sign.val • Sharp.second Y.datum := by
  obtain ⟨-,⟨h₁,h₂⟩,-⟩ := Y.prepared_pair h
  constructor
  · refine form_of_components ((Y.prepared h).components_eq.1.trans (h₁.trans ?_))
    exact funext fun x =>
      (congrFun (PreparedInput.components_metricField Y.datum.g) ((4:ℝ) • x)).symm
  · refine form_of_components ((Y.prepared h).components_eq.2.trans (h₂.trans ?_))
    funext x
    ext i j
    have H := congrFun (congrFun (congrFun
      (PreparedInput.components_metricField Y.datum.k) ((4:ℝ) • x)) i) j
    refine (congrArg (4 * Y.sign.val * ·) H.symm).trans ?_
    exact (fun r s => by ring : ∀ r s : ℝ, 4 * r * s = r * (4 * s)) _ _

/-- The cap of the export at zero is `z♯ = (g♯,k♯)` for the clock of the sign of the datum. -/
theorem exported_cap {h : Y.Prepared P} (V : Y.ProvisionalProduct h 1) {b : Bool}
    (hb : Registration.UnitTime.sign b = Y.sign.val) : (V.product.exported b).Cap Y.datum := by
  obtain ⟨h₁,h₂⟩ := V.product.exported_tensors b (zero b)
  have hz : Registration.UnitTime.sign b * (zero b).val = 0 := mul_zero _
  rw [(V.product.exported b).label_zero,hz] at h₁ h₂
  obtain ⟨k₁,k₂⟩ := Y.forward_cap h
  refine ⟨h₁.trans (V.product.development.initial_metric.trans k₁),h₂.trans ?_⟩
  refine (congrArg (Registration.UnitTime.sign b • ·)
    (V.product.development.initial_second.trans k₂)).trans ?_
  change Registration.UnitTime.sign b • Y.sign.val • Sharp.second Y.datum = _
  rw [← hb,smul_smul,sign_square,one_smul]

/-- The side of the export of a signed datum: `J_q = [-1,0]` for `q = -1`. -/
def side : Bool := decide (Y.sign.val = -1)

theorem side_sign : Registration.UnitTime.sign Y.side = Y.sign.val := by
  rcases Y.sign.property with h | h
  · have hs : Y.side = true := decide_eq_true h
    rw [hs,h]
    rfl
  · have hs : Y.side = false := decide_eq_false (by rw [h]; norm_num)
    rw [hs,h]
    rfl

namespace ProvisionalProduct

variable {Y} {h : Y.Prepared P} (V : Y.ProvisionalProduct h 1)

/-- **Definition** `st:fd180-6:export` for a signed datum and a provisional product of length one:
the export with the sign of the datum. -/
def exported : UnitSlab.{u} Y.side := V.product.exported Y.side

/-- Its phases `v_σ^q = qσ u_σ`, with `σ = 1` first. -/
def exportedPhases : Fin 2 → UnitPhase V.exported := V.product.exportedPhases Y.side

theorem exported_cap : V.exported.Cap Y.datum := Y.exported_cap V Y.side_sign

end ProvisionalProduct

end SignedDatum

end Curvature.LowReference.Selected
