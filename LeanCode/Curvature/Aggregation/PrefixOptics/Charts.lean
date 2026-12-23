import Curvature.Aggregation.PrefixOptics.Rows

/-!
# The two charts at the prescribed optical size

`st:fd147-3:optical`. The parameters of `D₀` and witnesses `ε_A,C_A'` of the angular cap bounds
determine the constants of the face records at distortion bound one, the constant `K_f` of the
parallel frames and a threshold for `η`, before the multipliers `C₀,M` and the product. On `D₀`
below the threshold both signed charts have the estimates of the quantitative ray theorem at
`h = C_b η`, the labels of `D₀` carry the face records at the broad bound `C_br η`, and both signs
give the input of the sharp theorem at every constant `K_g ≥ K_sh`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical (Bootstrap.Prefix)
open Optical.NormalData (Event Sign plus minus)
open Strategy.NormalGraph (prefixConstant one_le_prefixConstant)
open Strategy.Provisional

/-- The constants of the face records with the distortion bound one. -/
def atOne (k : RecordConstants) : RecordConstants :=
  { k with
    distortion := 1
    distortion_nonneg := zero_le_one }

/-- The input comparison `K_sh` of the sharp theorem at distortion bound one, the constants of the
face records and the constant `K_f` of the parallel frames. -/
def sharpInput (k : RecordConstants) (Kf : ℝ) : ℝ :=
  sharpCost (prefixConstant 1) k.chart Kf k.initial k.ordinary k.lapse

/-- Every number above `K_sh` is the input comparison for a larger frame constant. -/
theorem exists_frame_cost {k : RecordConstants} {Kf K : ℝ} (hf : 1 ≤ Kf)
    (hK : sharpInput k Kf ≤ K) : ∃ K' : ℝ, 1 ≤ K' ∧ sharpInput k K' = K :=
  ⟨Kf + (K - sharpInput k Kf),by linarith,by unfold sharpInput sharpCost; ring⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The conclusions of `st:fd147-3:optical` for a datum of `D₀`. The size is `h = C_b η`. -/
structure OpticalEstimates (C : DomainChoices p) (CA : ℝ) (k : RecordConstants) (Kf : ℝ)
    {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C X) :
    Prop where
  size : C.opticalCost CA * X.record.q.η ≤ 1/1000 ∧
    C.Cbr * X.record.q.η ≤ C.opticalCost CA * X.record.q.η
  /-- All conclusions of the quantitative ray theorem on `[0,S]` for both signs. -/
  charts : AngularEstimates D.uniform D.provisional.inputs.plusSeed
    (C.opticalCost CA * X.record.q.η)
  /-- The ray row on every face. -/
  row : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    rayRow X.T σ θ v X.S ≤ ENNReal.ofReal (C.opticalCost CA * X.record.q.η)
  /-- The sum of the four norms in `L²(dt)` on every ray. -/
  rays : ∀ {σ : Sign} {θ : Sphere} {v : ℝ} {γ : ℝ → Space}, IsRay X.T σ θ v γ →
    raySum X.T σ θ X.S γ ≤ ENNReal.ofReal (C.opticalCost CA * X.record.q.η)
  /-- The two cap tests, with the sum of their left sides. -/
  caps : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    |Real.log (X.T.b σ (0,x) θ)| + ‖angularD (fun ν => Real.log (X.T.b σ (0,x) ν)) θ‖ +
      ‖angularGram X.T σ (0,x) θ - innerSL ℝ‖ ≤ C.opticalCost CA * X.record.q.η
  rows : ∀ i, runningRow X.T i X.S ≤ ENNReal.ofReal (C.Cbr * X.record.q.η)
  isometry : CommonIsometry X.T (1/2400)
  /-- The face records on the labels of `D₀` at distortion bound one. -/
  records : ∃ F : FaceRecords (atOne k) D.provisional.inputs, F.labels = D.labels
  /-- Both full pull-back metrics have comparison two. -/
  comparison : ∀ (σ : Sign) (θ : Sphere), (D.labels.graphChart σ θ).Comparison 2 ∧
    (D.labels.angularChart σ θ).Comparison 2
  /-- The comparison of the two charts and their mixed norms. -/
  labels : ChartEstimates D.provisional.inputs D.normal.comparison D.labels.toPrefixLabels k.chart
    (C.opticalCost CA * X.record.q.η)
  /-- The lapse and the ordinary estimates in the angular and in the graph labels, with both bulk
  measures of every face. -/
  ordinary : ∃ (H : D.labels.toPrefixLabels.Comparison k.chart) (hK : k.chart ≤ k.face),
    LapseEstimates D.provisional.inputs D.normal H k.lapse ∧
      OrdinaryEstimates D.provisional.inputs D.normal.comparison H hK (C.Cbr * X.record.q.η)
        k.ordinary
  /-- The graph at `u = v` is the signed minus graph at level `-v`. -/
  level : ∀ (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 X.S, {x | X.T.u minus (t,x,θ) = v} =
    range fun y => (D.labels.graphChart minus θ).X (t,(-v,y))
  /-- The positive parallel frame on every face in the graph labels. -/
  frames : ∃ I : D.labels.toPrefixLabels.FrameInputs k.profiles k.chart k.initial k.ordinary
      k.lapse X.record.datum.input.d.η.toReal X.record.q.η (C.Cbr * X.record.q.η),
    ∀ (σ : Sign) (θ : Sphere) (v : ℝ), (D.labels.graphChart σ θ).ParallelFrame X.orientation v
      (I.broad σ θ v) Kf
  /-- The inputs of the sharp theorem on these labels. -/
  inputs : D.labels.toPrefixLabels.SharpInputs k.profiles k.chart k.initial k.ordinary k.lapse
    X.record.datum.input.d.η.toReal X.record.q.m X.record.q.η (C.Cbr * X.record.q.η)
  /-- Definition `st:fd112-2:prefix` at `(K_g,C_br η,η)` for every `K_g ≥ K_sh`. Its branches are
  the ones of the graph labels. -/
  sharp : ∀ Kg : ℝ, sharpInput k Kf ≤ Kg → ∀ F : Sharp.Cutoff,
    ∃ (h : max k.chart (prefixConstant 1) ≤ Kg)
      (Q : Bootstrap.Prefix F k.profiles Kg (C.Cbr * X.record.q.η) X.record.q.η X.S),
      ∀ hS σ θ, (Q.positive hS).branch σ θ =
        (D.labels.toPrefixLabels.branch inputs.comparison σ θ).enlarge h
  /-- The projection bases at reflected angles agree. -/
  bases : D.labels.plane = X.plane ∧
    ∀ (θ : Sphere) (i : Fin 2), (D.labels.plane plus (-θ) i : Space) = D.labels.plane minus θ i

/-- The section `u_- = v` is the graph of the signed minus phase at level `-v`. -/
theorem Domain.level_minus {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} (D : Domain C X) (θ : Sphere) (v : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 X.S) : {x | X.T.u minus (t,x,θ) = v} =
      range fun y => (D.labels.graphChart minus θ).X (t,(-v,y)) := by
  have hv (x : Space) : X.T.v minus (t,x) θ = -X.T.u minus (t,x,θ) := neg_one_mul _
  ext x
  refine ⟨fun hx => ⟨((D.labels.graphChart minus θ).inverse (t,x)).2,?_⟩,?_⟩
  · have h := (D.labels.graphChart minus θ).slices.left t ht x
    have hl := (D.labels.graphChart minus θ).level t ht
      ((D.labels.graphChart minus θ).inverse (t,x))
    rw [h] at hl
    have hl' : -v = ((D.labels.graphChart minus θ).inverse (t,x)).1 :=
      (congrArg Neg.neg (show X.T.u minus (t,x,θ) = v from hx)).symm.trans
        ((hv x).symm.trans hl)
    exact (congrArg (fun a => (D.labels.graphChart minus θ).X
      (t,(a,((D.labels.graphChart minus θ).inverse (t,x)).2))) hl').trans h
  · rintro ⟨y,rfl⟩
    have h := (D.labels.graphChart minus θ).level t ht (-v,y)
    exact neg_injective ((hv _).symm.trans h)

/-- **Lemma** `st:fd147-3:optical`. All constants and the threshold follow the parameters of `D₀`,
the cap witnesses and the heat profiles, and precede `C₀,M`, the product and `K_g`. -/
theorem optical_charts (C : DomainChoices p) {εA CA : ℝ}
    (hA : AngularWitness C.low.choices.toPreparation εA CA) (q : Heat.Profiles) :
    ∃ (k : RecordConstants) (Kf : ℝ), k.broad = C.Cbr ∧ k.cap = max 1 CA ∧
      k.label = 128 * C.opticalCost CA ∧ k.profiles = q ∧ 1 ≤ Kf ∧
        C.Small fun X D => OpticalEstimates C CA k Kf X D := by
  obtain ⟨a,k,hK,ha,hd,hb,hc,hl,hq,H⟩ := face_inputs C.low.choices q hA zero_le_one
    C.low.one_le_K₀ C.one_le_Cbr
  have hcost := C.opticalCost_bounds CA
  rw [hcost.2.2.2] at hl
  obtain ⟨Kf,hKf,hframe⟩ := exists_parallelFrame (C := k.initial) k.one_chart k.one_ordinary
    k.one_lapse
  refine ⟨k,Kf,hb,hc,hl,hq,hKf,min (1/64) (min a εA),
    ⟨lt_min (by norm_num) (lt_min ha hA.range.1),min_le_left _ _⟩,?_⟩
  obtain ⟨dist,broad,chart,seed,cap,label,initial,lapse,ordinary,face,prof,h₀,h₁,h₂,h₃,h₄,h₅,h₆,
    h₇,h₈,h₉⟩ := k
  obtain rfl : dist = 1 := hd
  intro μ ε X D hη
  have hη₀ : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hmη : X.record.q.m ≤ X.record.q.η := X.record.sizes.2.2.2.2.1
  have hm₀ : 0 ≤ X.record.q.m := X.record.scale.1.le.trans X.record.sizes.2.2.2.1
  obtain ⟨F,hF,hr,hang,hchart,⟨Hc,hlapse,hord⟩,hcmp⟩ := H X.record.datum.input
    X.record.datum.threshold D.provisional.inputs D.normal D.labels
      (hη.trans ((min_le_right _ _).trans (min_le_left _ _))) D.broadRows
  have hηA : X.record.q.η ≤ εA := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [hcost.2.2.2] at hr hang hchart
  have hsize : C.opticalCost CA * X.record.q.η ≤ 1/1000 := by
    have : 128 * (C.opticalCost CA * X.record.q.η) ≤ 1/800 := hr
    linarith
  have hbr : C.Cbr * X.record.q.η ≤ C.opticalCost CA * X.record.q.η :=
    mul_le_mul_of_nonneg_right hcost.2.1 hη₀
  have hr₁ : C.Cbr * X.record.q.η ∈ Icc (0:ℝ) 1 :=
    ⟨Domain.size_nonneg (C := C) (X := X),by linarith⟩
  have hcap := hF ▸ F.caps
  have ho := hF ▸ F.ordinary
  have hsharp := D.provisional.inputs.sharpInputs Hc hcap ho F.lapse hr₁ D.broadRows.rays
    D.labels.paths
  have hfr := D.provisional.inputs.frameInputs Hc hcap ho h₇ (fun y hy =>
    (F.lapse.gradient hm₀ hy).trans (mul_le_mul_of_nonneg_left hmη (zero_le_one.trans h₇))) hr₁
      D.broadRows.rays
  exact {
    size := ⟨hsize,hbr⟩
    charts := hang
    row := fun σ θ v => (D.broadRows.rays σ θ v).trans (ENNReal.ofReal_le_ofReal hbr)
    rays := D.ray_tests CA
    caps := D.cap_tests hA hηA
    rows := D.rows
    isometry := D.isometry
    records := ⟨F,hF⟩
    comparison := fun σ θ => ⟨(hcmp σ θ).1,(hcmp σ θ).2.1⟩
    labels := hchart
    ordinary := ⟨Hc,hK,hlapse,hord⟩
    level := fun θ v t ht => D.level_minus θ v ht
    frames := ⟨hfr,fun σ θ v => hframe hfr σ θ v⟩
    inputs := hsharp
    sharp := by
      intro Kg hKg G
      obtain ⟨K',h',rfl⟩ := exists_frame_cost hKf hKg
      exact ⟨(hsharp.cost_bounds h').2.1,hsharp.sharpPrefix h' G,fun _ _ _ => rfl⟩
    bases := ⟨D.plane,fun θ i => by rw [D.plane]; exact (X.plane_agree θ).1 i⟩ }

end Curvature.Aggregation.PrefixData
