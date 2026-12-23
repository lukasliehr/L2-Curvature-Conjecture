import Curvature.Strategy.PrefixWaves.OpticalMono

/-!
# The optical estimates of the face records on one prefix

Step 2 of `st:a28-optical-prefix:main`, as far as it uses the broad rows, the primitive of the
curvature component and the completed lemmas `st:fd152-4:face-inputs`, `st:fd152-4:angular` and
`st:fd152-4:traces`. The constants of the face records and one constant `C₀` are chosen before the
datum. For every `C ≥ C₀` the linear bounds hold with the right side `Cη`, and the bounds of the
lapse even with `Cm`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.PrefixWaves

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace.Traces (Primitive)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ShortNull (Strip)
open Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model
local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The charts of `st:short-null:fixed:charts` for both signs with comparison two. They are the
charts with the angular labels `(v_σ,d_ωv_σ)`, on every leaf and as slab charts of every level of
`v_σ` whose generator is `T + V`. -/
def ShortNullCharts (I : Inputs P D hs S d z) : Prop :=
  ∀ (σ : Sign) (θ : Sphere) (a : AngularBasis θ), ∃ C : FaceChart I.transported σ θ,
    (∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels I.transported σ a (t,x)) ∧
    (∀ t ∈ Icc 0 S, ∃ Φ : ShortNull.LeafChart 𝓘(ℝ,Space) (I.transported.slab.h t)
      (fun x => I.transported.v σ (t,x) θ) 2, ∀ q, Φ.map q = C.X (t,q)) ∧
    ∀ v : ℝ, ∃ N : ShortNull.Slab A₀ I.field (cutClock I.times) 0 S 2,
      N.carrier = {q | I.transported.v σ (incl q) θ = v} ∧
      (∀ q, dι q (N.L q) = I.T (incl q) + (0,I.transported.V σ (incl q) θ)) ∧
      ∀ q ∈ Strip 0 S, incl (N.Ψ q) = (q.1,C.X (q.1,(v,q.2)))

section Outputs

variable {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I)

/-- All first angular estimates of `st:first-angular:broad-transfer:main` in the angular and in the
graph labels, on every part B of every face, with the bound C for `W = d_ωV[w]` and the right side
`Cη` for all other magnitudes. -/
structure AngularOutputs (C : ℝ) : Prop where
  small : z.η ≤ k.angularThreshold
  round : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) (B : Set (ℝ × R₂)),
    AngularRows (fun N m => (F.labels.angularChart σ θ).restricted v B N
      ((F.angularFace small σ θ v hw).length m)) C (C * z.η)
  graph : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) (B : Set (ℝ × R₂)),
    AngularRows (fun N m => (F.labels.graphChart σ θ).restricted v B N
      ((F.angularFace small σ θ v hw).length m)) C (C * z.η)
  /-- The norms of a measurable part in the two labels agree except for the norm S, which costs at
  most the comparison of the charts. -/
  transfer : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) (B : Set (ℝ × R₂)),
    NullMeasurableSet B (Sharp.slab S) → ∀ N m,
      (F.labels.graphChart σ θ).restricted v (F.labels.strip σ θ v ⁻¹' B) N
          ((F.angularFace small σ θ v hw).length m) ≤ ENNReal.ofReal k.chart *
        (F.labels.angularChart σ θ).restricted v B N ((F.angularFace small σ θ v hw).length m) ∧
      (N ≠ .S → (F.labels.graphChart σ θ).restricted v (F.labels.strip σ θ v ⁻¹' B) N
          ((F.angularFace small σ θ v hw).length m) =
        (F.labels.angularChart σ θ).restricted v B N ((F.angularFace small σ θ v hw).length m))
  frame : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1),
    pointSup I.transported σ θ v S ((F.angularFace small σ θ v hw).length .W) ≤ ENNReal.ofReal C
  /-- The observer norm of `DW` in the graph labels and the pointwise bound of `p = d_ωb[w]`. -/
  observer : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1),
    (F.labels.graphChart σ θ).maxNorm v S ((F.angularFace small σ θ v hw).length .observer) +
      pointSup I.transported σ θ v S ((F.angularFace small σ θ v hw).length .p) ≤
        ENNReal.ofReal (C * z.η)

/-- All conclusions of `st:strichartz-energy-bridge:fixed-optical:traces` for the signed faces of
the records, with the linear bounds `Cη` on the full faces, on every restriction `[r,s]` with
`r < s` and on every singleton. The frame Hessian in (Ht) and (H4) is `(e_i(e_ku_σ))`. On a
singleton the section bounds remain and the bulk norms vanish. The constants `C₁` and `C₂` are those
of the trace predicates. -/
structure TraceOutputs (C C₁ C₂ : ℝ) : Prop where
  optical : F.signedFaces.OpticalBounds (C * z.η)
  restricted : ∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
    F.signedFaces.RestrictedBounds hrs (Icc_subset_Icc h₀ hs) (C * z.η)
  conditions : ∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
    F.signedFaces.RestrictedConditions hrs (Icc_subset_Icc h₀ hs) C₁ C₂
  pairs : ∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
    let U := I.uniform F.normal.comparison
    let K := Time.Domain.closedInterval (h₀.trans_lt hrs)
    let hK : K.carrier ⊆ U.times.carrier := Icc_subset_Icc le_rfl hs
    let B := U.cutting (h₀.trans_lt hrs) hK
    letI := B.charts
    letI := B.manifold
    letI := TimeCut.leafCharts (t := cutClock U.times) (K := K) (J := U.times) hK
    letI := TimeCut.leafManifold (t := cutClock U.times) (K := K) (J := U.times) hK
    (F.signedFaces.prefixPair (h₀.trans_lt hrs) hK ⟨h₀,hrs.le⟩).Bounds C₁
  singleton : ∀ t ∈ Icc 0 S, F.signedFaces.SingletonBounds t (C * z.η)

/-- The optical estimates of the face records on one positive prefix. All linear bounds have the
right side `Cη`, or `Cm` for the lapse. The numbers `r = max(C_br,C_cap)η` and `h = C_br η` are the
ray size of the charts and the size of the ordinary face data. -/
structure PrefixOptics (hK : k.chart ≤ k.face) (C C₁ C₂ : ℝ) : Prop where
  small : 128 * (max k.broad k.cap * z.η) ≤ 1/800
  /-- The quantitative ray theorem, with (D1)–(D5) at `1/800` on every interval in `[0,S]`. -/
  rays : AngularEstimates (I.uniformDatum F.normal.comparison) I.plusSeed
    (max k.broad k.cap * z.η)
  /-- The two transported charts, their transition and the comparison of their mixed norms. -/
  charts : ChartEstimates I F.normal.comparison F.labels.toPrefixLabels k.chart
    (max k.broad k.cap * z.η)
  /-- The lapse estimates on both charts. -/
  lapse : LapseEstimates I F.normal F.comparison C
  /-- The two energy theorems and the ordinary mixed norms in both charts, with both choices of the
  bulk measure. -/
  ordinary : OrdinaryEstimates I F.normal.comparison F.comparison hK (k.broad * z.η) C
  comparison : ∀ (σ : Sign) (θ : Sphere), (F.labels.graphChart σ θ).Comparison 2 ∧
    (F.labels.angularChart σ θ).Comparison 2
  /-- The metrics of the transported sections have comparison two in both charts. -/
  sections : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ (v : ℝ) (y e : R₂),
    ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (F.labels.graphChart σ θ).metric (t,(v,y)) (0,e) (0,e) ∧
      (F.labels.graphChart σ θ).metric (t,(v,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) ∧
    ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (F.labels.angularChart σ θ).metric (t,(v,y)) (0,e) (0,e) ∧
      (F.labels.angularChart σ θ).metric (t,(v,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2)
  short_null : ShortNullCharts I
  angular : AngularOutputs F C
  traces : TraceOutputs F C C₁ C₂

end Outputs

/-- The optical estimates of `st:a28-optical-prefix:main` which follow from the broad rows and from
primitives of `nρ` of size `C_sη`. The threshold a, the constants of the face records and `C₀, C₁,
C₂` are chosen after the preparation, the angular witnesses, `d₀`, `K₀`, `C_br`, `C_s` and the heat
profiles, and before the datum. The labels R are the given ones, and C is any constant above
`C₀`. -/
theorem prefix_optics (P : Choices p) {εA CA d₀ K₀ Cbr Cs : ℝ} (q : Heat.Profiles)
    (hA : AngularWitness P.toPreparation εA CA) (hd : 0 ≤ d₀) (hK₀ : 1 ≤ K₀) (hbr : 1 ≤ Cbr)
    (hCs : 1 ≤ Cs) :
    ∃ (a : ℝ) (k : RecordConstants) (hK : k.chart ≤ k.face) (C₀ C₁ C₂ : ℝ), 0 < a ∧
      (k.distortion = d₀ ∧ k.broad = Cbr ∧ k.cap = max 1 CA ∧ k.label = 128 * max Cbr (max 1 CA) ∧
        k.profiles = q) ∧ 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {C : ℝ}, C₀ ≤ C → ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ}
        {z : Sizes} (I : Inputs P D hs S d z) (N : NormalRecord I k.distortion)
        (R : I.Qualitative N.comparison), z.η ≤ a → BroadRows I (Cbr * z.η) →
        (∀ F : FaceRecords k I, F.labels = R → ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
          ∃ Q : Primitive S (F.source σ θ v), Q.size ≤ ENNReal.ofReal (Cs * z.η)) →
        ∃ F : FaceRecords k I, F.labels = R ∧ PrefixOptics F hK C C₁ C₂ := by
  obtain ⟨a₁,k,hK,ha₁,h₁,h₂,h₃,h₄,h₅,key⟩ := face_inputs P q hA hd hK₀ hbr
  obtain ⟨ha₂,CA',hCA',ang⟩ := first_angular k
  obtain ⟨C₂,hC₂,tr⟩ := face_traces
  obtain ⟨a₃,Ct,C₁,ha₃,hCt,hC₁,trk⟩ := tr k hCs
  refine ⟨min a₁ (min k.angularThreshold a₃),k,hK,max (max k.lapse k.ordinary) (max CA' Ct),C₁,C₂,
    lt_min ha₁ (lt_min ha₂ ha₃),⟨h₁,h₂,h₃,h₄,h₅⟩,
    k.one_lapse.trans ((le_max_left _ _).trans (le_max_left _ _)),hC₁,hC₂,?_⟩
  intro C hC D hs S d z I N R hz hB hQ
  have c₁ : k.lapse ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans hC
  have c₂ : k.ordinary ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans hC
  have c₃ : CA' ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have c₄ : Ct ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hη : 0 ≤ z.η := z.η_mem.1.le
  have e₃ : CA' * z.η ≤ C * z.η := mul_le_mul_of_nonneg_right c₃ hη
  have e₄ : Ct * z.η ≤ C * z.η := mul_le_mul_of_nonneg_right c₄ hη
  have hz₂ : z.η ≤ k.angularThreshold :=
    hz.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨F,rfl,hr,hrays,hcharts,⟨H,hl,ho⟩,hcomp⟩ := key D hs I N R (hz.trans (min_le_left _ _)) hB
  have ht := trk F (hz.trans ((min_le_right _ _).trans (min_le_right _ _))) (hQ F rfl)
  rw [← h₂,← h₃] at hr hrays hcharts
  rw [← h₂] at ho
  refine ⟨F,rfl,⟨hr,hrays,hcharts,lapseEstimates_mono hl c₁,ordinaryEstimates_mono ho c₂,
    fun σ θ => ⟨(hcomp σ θ).1,(hcomp σ θ).2.1⟩,fun σ θ t ht v y e => (hcomp σ θ).2.2 t ht v y e,
    F.angular.short_null,?_,?_⟩⟩
  · exact {
      small := hz₂
      round := fun σ θ v _ hw B => angularRows_mono ((ang F hz₂ σ θ v hw).1 B) c₃ e₃
      graph := fun σ θ v _ hw B => angularRows_mono ((ang F hz₂ σ θ v hw).2.1 B) c₃ e₃
      transfer := fun σ θ v _ hw B hB => (ang F hz₂ σ θ v hw).2.2.1 B hB
      frame := fun σ θ v _ hw =>
        (ang F hz₂ σ θ v hw).2.2.2.1.trans (ENNReal.ofReal_le_ofReal c₃)
      observer := fun σ θ v _ hw =>
        (ang F hz₂ σ θ v hw).2.2.2.2.trans (ENNReal.ofReal_le_ofReal e₃) }
  · exact {
      optical := ht.1.mono e₄
      restricted := fun h₀ hrs hs => restrictedBounds_mono (ht.2.1 h₀ hrs hs).1 e₄
      conditions := fun h₀ hrs hs => (ht.2.1 h₀ hrs hs).2.1
      pairs := fun h₀ hrs hs => (ht.2.1 h₀ hrs hs).2.2
      singleton := fun t h => singletonBounds_mono (ht.2.2 t h) e₄ }

end Curvature.Strategy.PrefixWaves
