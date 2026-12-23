import Curvature.LowReference.Choices.Scales

/-!
# Provisional and qualitative data of the normalized product

For `st:fd180-5:labels`. At the choices of `st:fd180-5:choices` every normal record with
`max(η,β) ≤ δ_pre` carries the provisional inputs of `st:fd152-2:inputs` with the sizes `(m,η,β)`,
the comparison `Λ = 2e^{2d_*}` and the sum-norm `C¹` path of `1 - n`. The three running rows are at
most `C_br η ≤ h/4`, so the broad rows of every face have the same bound. For every qualitative
record of `st:fd152-4:paths` on these inputs, at any normal comparison, both transported charts and
their sections have comparison two, and the angular estimates of `st:fd152-4:face-inputs` hold at
`h_ray = C_ray η` with `C_ray = max(C_br,C_cap)`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Initial.Annulus (Parameters)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional
open Strategy.RowAgreement (PrefixAgree)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {ε : ℝ} (N : Record.{u} V.multipliers ε)
    (hδ : max N.q.η N.q.β ≤ V.δpre)
include h hδ

/-- `1 - n` is a `C¹` path in the sum of the `L⁶` and gradient norms, by the exterior lemma. -/
theorem lapse_path : N.datum.LapsePath :=
  (h.common.cap.exterior N.datum (h.distortion.trans V.common.d₀_le.2.2.2.2)
    ((h.tests N.scale rfl hδ).1.trans V.common.m₀_le.2.2)).2.1

/-- The provisional inputs of the normalized product on `[0,S]`, with the sizes `(m,η,β)`. -/
def provisional : Inputs V.low.choices N.datum.input N.datum.threshold N.S V.multipliers.d
    (N.q.sizes N.unit) :=
  N.datum.inputs N.unit N.exteriorData (h.lapse_path N hδ)

/-- The inputs have the metric, the frame and the phases of the record, and its sizes. -/
theorem provisional_geometry : (h.provisional N hδ).toGeometry = N.datum.geometry ∧
    (N.q.sizes N.unit).m = N.q.m ∧ (N.q.sizes N.unit).η = N.q.η ∧ (N.q.sizes N.unit).β = N.q.β :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The qualitative data exist for all choices of the round bases, with the conclusions of
`st:fd152-4:prefix-inputs` on every prefix. -/
theorem qualitative (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :
    ∃ (K : ℝ) (R : (h.provisional N hδ).Qualitative (Λ := prefixConstant V.multipliers.d)
      N.datum.compared), R.round = round ∧ PrefixConclusions R K :=
  h.common.input.qualitative N.datum N.unit (((le_max_left _ _).trans
    (h.tests N.scale rfl hδ).2.2.1).trans h.ceilings.optical_le.2.2.2.1) N.exteriorData
      (h.lapse_path N hδ) round

omit h hδ in
private theorem face_le (T : Dispersive.Rays.TransportedDatum N.S) (i : Fin 3) (σ : Sign)
    (θ : Sphere) (v r : ℝ) :
    ![rayRow T σ θ v r,supremumRow T σ θ v r,shearRow T σ θ v r] i ≤ runningRow T i r :=
  le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le v le_rfl))

/-- The three broad rows at `C_br η` on every face of both signs. -/
theorem broad_rows : BroadRows (h.provisional N hδ) (V.common.optical.Cbr * N.q.η) := by
  have hf (i : Fin 3) (σ : Sign) (θ : Sphere) (v : ℝ) :=
    (face_le N N.datum.geometry.transported i σ θ v N.S).trans
      ((h.optical_conclusions N hδ).rows i N.S ⟨N.length.1.le,le_rfl⟩)
  refine ⟨hf 0,fun σ θ v => ?_,hf 2⟩
  obtain ⟨K,R,-⟩ := h.qualitative N hδ fun _ ν =>
    (stdOrthonormalBasis ℝ (Angular.planeAt ν)).reindex (finCongr (Angular.planeAt_finrank ν))
  exact ((R.graphChart σ θ).supremumRow_eq (c := v) N.datum.geometry.transported.pos
    le_rfl).symm.trans_le (hf 1 σ θ v)

/-- The conclusions of `st:fd152-4:face-inputs` at `1,K₀,C_br` on the qualitative and normal records
at S. They hold for every qualitative record R, at any normal comparison: the face records have the
bases and both charts of R, the angular estimates hold at `h_ray = C_ray η`, and both charts of R
and their sections have comparison two. -/
theorem face_records {Λ : ℝ} {hc : Compared (h.provisional N hδ).toFramed Λ}
    (R : (h.provisional N hδ).Qualitative hc) :
    ∃ F : FaceRecords V.common.optical.faces (h.provisional N hδ),
      (F.labels.plane = R.plane ∧ F.labels.round = R.round ∧ F.labels.graph = R.graph ∧
        F.labels.angular = R.angular) ∧
      AngularEstimates ((h.provisional N hδ).uniformDatum F.normal.comparison)
        (h.provisional N hδ).plusSeed (V.common.Cray * N.q.η) ∧
      ∀ (σ : Sign) (θ : Sphere),
        (R.graphChart σ θ).Comparison 2 ∧ (R.angularChart σ θ).Comparison 2 ∧
          ∀ t ∈ Icc 0 N.S, ∀ (c : ℝ) (y e : EuclideanSpace ℝ (Fin 2)),
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) ∧
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) := by
  have hk := h.common.optical.records
  have N₁ : Strategy.Provisional.NormalRecord (h.provisional N hδ)
      V.common.optical.faces.distortion :=
    N.datum.normalRecord (V.multipliers.range.2.trans_eq hk.distortion.symm)
  have hA : PrefixAgree (h.provisional N hδ).transported (h.provisional N hδ).transported N.S :=
    Strategy.RowAgreement.agree_of_fields (h.provisional N hδ).toGeometry
      (h.provisional N hδ).toGeometry N.length.1 le_rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
        fun _ _ _ _ => rfl
  let R₁ : (h.provisional N hδ).Qualitative N₁.comparison :=
    QualitativeRecord.cut ((h.provisional N hδ).uniformDatum N₁.comparison) hA R fun _ _ => rfl
  have ha : (N.q.sizes N.unit).η ≤ V.common.optical.af :=
    ((le_max_left _ _).trans (h.tests N.scale rfl hδ).2.2.1).trans h.ceilings.optical_le.2.2.2.2
  obtain ⟨F,hF,-,hE,-,-,hR⟩ := hk.records N.datum.input N.datum.threshold (h.provisional N hδ) N₁ R₁
    ha (h.broad_rows N hδ)
  exact ⟨F,⟨congrArg (fun L => L.plane) hF,congrArg (fun L => L.round) hF,
    congrArg (fun L => L.graph) hF,congrArg (fun L => L.angular) hF⟩,hE,fun σ θ => hR σ θ⟩

end Curvature.NormalRecord.PrefixParameters.Admissible
