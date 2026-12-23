import Curvature.Aggregation.PrefixAngular.Graph
import Curvature.Strategy.FaceRecords.Broad

/-!
# The broad input on the original product

For `st:fd147-3:broad`. The face records of the optical lemma at distortion bound one give, at the
size `ℓ = η`, the broad inputs at `(K_o,Λ_g,S,C_bη,η)` on the product of the datum. The slab, the
phases and the seed are the ones of the datum and the charts are the angular labels of `D₀`, turned
to an arbitrary round basis. On every initial section of both signs the directional bounds hold in
the essential norms with `K_o` and `K_oη`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere planeAt)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (AssemblyChoices)
open Optical.FixedFace (BroadInputs FaceDirection turn)
open Optical.InitialCap (GraphRecord)
open Optical.NormalData (Sign plus minus)
open Optical.NormalizedPhase (AngularBasis)
open PrefixData
open Strategy.Provisional

/-- A face of a broad input with a round unit vector. -/
def faceDirection {K Λ s h η : ℝ} (I : BroadInputs K Λ s h η) (σ : Sign) {θ : Sphere}
    (b : AngularBasis θ) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) : FaceDirection K Λ s h η :=
  { I with σ := σ, θ := θ, level := v, a := b, v := w, unit := hw }

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The records of `st:fd147-3:broad` on the product of a datum of `D₀` for the parameters `P` of
the angular assembly: the broad input at `(K_o,Λ_g,S,h,η)` and the graph part of `depth:common-cap`
at `(K₀,h,η)`. -/
structure BroadGraph (P : AssemblyChoices p) {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} (D : Domain C X) (h : ℝ) where
  broad : BroadInputs P.Ko P.par.Λ X.S h X.record.q.η
  /-- The normal product with its adapted frame is the one of the datum. -/
  framed : broad.slab.toFramed = X.record.datum.framed
  phases : broad.u = X.T.u
  seed : ∀ (x : Space) (θ : Sphere), broad.seed (x,θ) = X.T.u plus (0,x,θ)
  /-- The charts are the angular labels of `D₀` in the given round basis. -/
  charts : ∀ (σ : Sign) {θ : Sphere} (b : AngularBasis θ), ∀ t ∈ Icc 0 X.S, ∀ q : FaceLabels,
    (broad.chart σ b).Φ t q = D.labels.angular σ θ t (q.1,turn b (D.labels.round σ θ) q.2)
  /-- The two directional cap inequalities on every initial section of both signs. -/
  directional : ∀ (σ : Sign) {θ : Sphere} (b : AngularBasis θ) (v : ℝ) {w : planeAt θ}
    (hw : ‖w‖ = 1), (faceDirection broad σ b v hw).capNorm ⊤ .W ≤ ENNReal.ofReal P.Ko ∧
      (faceDirection broad σ b v hw).capNorm ⊤ .p +
        ((faceDirection broad σ b v hw).capNorm 2 .C +
          (faceDirection broad σ b v hw).capNorm 2 .Z) ≤ ENNReal.ofReal (P.Ko * X.record.q.η)
  /-- The transported graphs of both signs over the slab with `u_-` and the partner `u_+`. -/
  graph : GraphRecord ((uniform D).buffer minus) (X.T.u plus) P.K₀ h X.record.q.η
  /-- The orientation of the graphs is the one of the adapted frame of the broad record. -/
  orientation : ∀ σ θ, ∀ t ∈ Icc 0 X.S, ∀ x : Space,
    (graph.branch σ θ).o.fibre (t,x) = (broad.slab.frame (t,x)).orientation
  /-- The graphs are the graph labels of `D₀`, which start from the projection bases of X. -/
  labels : ∀ (σ : Sign) (θ : Sphere), (graph.branch σ θ).x = (D.labels.graphChart σ θ).X ∧
    ∀ i, (graph.branch σ θ).axes.a i = X.plane σ θ i

section Datum
variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    {D : Domain C X}

/-- The number `H = max(C_br,C_cap)` of the face records is `C_b`. -/
theorem ray_eq {k : RecordConstants} {CA : ℝ} (hb : k.broad = C.Cbr) (hc : k.cap = max 1 CA) :
    (atOne k).ray = C.opticalCost CA := by
  rw [← (C.opticalCost_bounds CA).2.2.2,← hb,← hc]
  rfl

/-- The essential norm of a bounded magnitude on an initial section. -/
theorem capNorm_top_le {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η) {B : ℝ}
    (H : ∀ x : Space, I.length .W (0,x) ≤ B) : I.capNorm ⊤ .W ≤ ENNReal.ofReal B := by
  rw [FaceDirection.capNorm,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun y => ?_)
  exact (Real.enorm_of_nonneg (I.length_nonneg .W _)).trans_le (ENNReal.ofReal_le_ofReal (H _))

/-- The records exist as soon as the optical estimates hold and `η` is at most the threshold of the
broad record at `(K_o,Λ_g)`. -/
theorem exists_broadGraph {CA Kf : ℝ} {k : RecordConstants} (E : OpticalEstimates C CA k Kf X D)
    (hb : k.broad = C.Cbr) (hc : k.cap = max 1 CA) (hf : 1 ≤ Kf) {P : AssemblyChoices p}
    (hP : P.par.Λ = C.buffer.par.Λ) (hK : sharpInput k Kf ≤ P.K₀)
    (hL : (atOne k).Large P.par.Λ P.Ko)
    (hη : X.record.q.η ≤ (atOne k).broadThreshold P.par.Λ P.Ko) :
    Nonempty (BroadGraph P D (C.opticalCost CA * X.record.q.η)) := by
  obtain ⟨F,hF⟩ := E.records
  have hcmp : Compared D.provisional.inputs.toFramed P.par.Λ := by
    rw [hP,ratio_eq]
    exact D.normal.comparison
  have hs := X.initial.1.2.2.2.2
  have h₀ : 0 ≤ X.record.q.η := sizes_eta.1
  have B := (atOne k).sizes P.par.ellipticity hL (z := X.record.q.sizes X.record.unit) hη
    (ℓ := X.record.q.η) (max_le hs.2 le_rfl) (le_mul_of_one_le_left h₀ (by norm_num))
  rw [ray_eq hb hc] at B
  exact ⟨{
    broad := F.broadOf hcmp B
    framed := rfl
    phases := rfl
    seed := fun _ _ => rfl
    charts := fun σ θ b t ht q => by
      rw [← hF]
      exact F.broad_chart hcmp B σ b ht q
    directional := fun σ θ b v w hw =>
      ⟨capNorm_top_le _ (F.broad_initial hcmp B σ b v hw).1,F.broad_cap hcmp B σ b v hw⟩
    graph := graphRecord E hf hK E.size.2
    orientation := fun _ _ _ _ _ => rfl
    labels := fun σ θ => ⟨rfl,fun i => by
      rw [← E.bases.1]
      rfl⟩ }⟩

end Datum
end Curvature.Aggregation.PrefixAngular
