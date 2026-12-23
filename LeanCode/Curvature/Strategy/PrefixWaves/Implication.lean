import Curvature.LowReference.Choices.Optical
import Curvature.Strategy.PrefixWaves.Main

/-!
# The optical numbers of the low choices

Item 2 of `st:fd180-5:choices`. The constants of `st:a28-optical-prefix:main` at the preparation and
the constant `K₀` of item 1 are the optical numbers of the text: `d_opt = d₀`, `η_opt = η₀` and the
same `h, C_br, C_opt, K_W, η_*`. The uniform implication holds for every normal record over the low
choices, since its datum is a selected datum. The rows, (D1)–(D5) and the alignment are fields of
the theorem on the full interval. The traces of the frame Hessian on the sections are those at the
single times, and the traces on the faces are (H4) on the full cut. The fixed-face wave data are
taken at the comparison two.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere)
open Lapse (UniformProduct)
open NormalizedPhase.Product (cutClock)
open Strategy (Sign)
open Strichartz (frameH)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

/-- The bound in (H4) on the full cut `[0,S]` for the frame Hessian of `u_σ` holds in `L⁴` of the
whole face. -/
theorem full_hessian {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D) {E : ℝ} (hS : 0 < S)
    (h : W.RestrictedBounds hS Subset.rfl E) (σ : Sign) (θ : Sphere) (v : ℝ) (i k : Fin 3) :
    eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) 4 (W.faceMeasure σ θ v) ≤
      ENNReal.ofReal E := by
  let K := Time.Domain.closedInterval hS
  let C := D.cutting hS Subset.rfl
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
  have hH := (h σ).1.2.2 i k θ (σ.val*v)
  have hm := (W.restricted_measures σ θ hS Subset.rfl (σ.val*v)).2
  have hu : window D 0 S = univ := eq_univ_of_forall fun p => p.1.property
  rw [← mul_assoc,sign_square,one_mul,hu,Measure.restrict_univ] at hm
  rw [← hm,eLpNorm_map_measure (W.entry_continuous σ θ i k).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  refine (congrArg (eLpNorm · 4 _)
    (funext (W.restricted_entry σ θ hS Subset.rfl i k))).symm.trans_le ?_
  exact hH

end Curvature.Optical.SignedFaces

namespace Curvature.Strategy.PrefixWaves

open Angular (Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (CapChoices Low Multipliers OpticalConclusions OpticalNumbers Record exists_face)
open Optical.NormalData (Sign)
open ProductSlab (η₀)
open Provisional (RecordConstants)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The numbers of item 2 of `st:fd180-5:choices` given by the constants of
`st:a28-optical-prefix:main`, with a threshold and constants of `st:fd152-4:face-inputs` at the
distortion bound one. Both trace constants are `C_opt`. -/
def OpticalConstants.numbers (w : OpticalConstants) (af : ℝ) (k : RecordConstants) :
    OpticalNumbers where
  dopt := w.record.distortion
  h := w.h
  ηopt := w.threshold
  Cbr := w.bootstrap.broad
  Copt := w.linear
  K := w.wave
  η := η₀ w.wave
  faces := k
  af := af
  CH := w.linear.toNNReal
  C₄ := w.linear.toNNReal

/-- The conclusions of the uniform implication for one normal record with `d_* ≤ d₀` and
`max(η,β) ≤ η₀`. -/
theorem OpticalConstants.Guarantee.conclusions {w : OpticalConstants} {L : Low p} {K₀ : ℝ}
    (G : w.Guarantee.{u} L.choices K₀) (af : ℝ) (k : RecordConstants) {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε) (hd : μ.d ≤ w.record.distortion) (hη : max N.q.η N.q.β ≤ w.threshold) :
    OpticalConclusions (w.numbers af k) N := by
  have hS : N.S ∈ Ioc 0 N.S := ⟨N.length.1,le_rfl⟩
  have H := G.selected N.datum hd hη
  obtain ⟨E⟩ := H.exterior.exterior
  let I := N.datum.inputs (w.size_le_one hη) E H.exterior.lapse_path
  have O : InputOutputs w K₀ I := H.outputs I rfl
  obtain ⟨hc,K,R,-,hP⟩ := O.labels fun _ θ => Optical.PhaseSlab.planeBasis θ
  obtain ⟨N',R',-⟩ := hP.prefixes w.record.distortion ⟨hd,w.distortion_mem.2⟩ N.S hS
  have B : PrefixOutputs w I N' R' := O.prefixes N.S hS N' R'
  obtain ⟨F,-,hF⟩ := B.optics
  refine OpticalConclusions.of_wave (fun i r hr => O.rows.bound i r hr) O.rows.size
    (fun σ => (B.aligned σ _ Subset.rfl ordConnected_Icc).1)
    (fun σ => (B.aligned σ _ Subset.rfl ordConnected_Icc).2)
    (fun σ i k θ v t ht => ?_) (fun σ i k θ v => ?_) (N.wave_two O.waves.data)
  · have hb := (hF.traces.singleton t ht).hessian_trace σ θ (σ.val*v) i k
    rw [← (F.signedFaces.leaf_measures σ θ (N.phases.signed σ θ) v).1 t ht] at hb
    exact hb
  · have hb := F.signedFaces.full_hessian N.length.1
      (hF.traces.restricted le_rfl N.length.1 le_rfl) σ θ (σ.val*v) i k
    rw [← (F.signedFaces.leaf_measures σ θ (N.phases.signed σ θ) v).2] at hb
    exact hb

/-- **The uniform implication** of item 2 of `st:fd180-5:choices` at every threshold `a_q`. -/
theorem OpticalConstants.Guarantee.implication {w : OpticalConstants} {P : CapChoices p} {K₀ : ℝ}
    (G : w.Guarantee.{u} P.low.choices K₀) (af : ℝ) (k : RecordConstants) (aq : ℝ) :
    (w.numbers af k).Implication.{u} P aq :=
  fun N hd hη _ _ => G.conclusions af k N hd hη

/-- The numbers of item 2 exist for all choices of item 1. They retain the constants w of
`st:a28-optical-prefix:main` with their full guarantee at the preparation and the constant `K₀` of
item 1, and the conditions hold at every threshold `a_q` of item 3. -/
theorem exists_optical {P : CapChoices p} (hP : P.Admissible.{u}) :
    ∃ (w : OpticalConstants) (af : ℝ) (k : RecordConstants),
      w.Guarantee.{u} P.low.choices P.low.K₀ ∧
        ∀ aq : ℝ, (w.numbers af k).Admissible.{u} P aq := by
  obtain ⟨w,G⟩ := optical_prefix.{u} P.low.choices hP.one_le_K₀
  obtain ⟨af,k,haf,hk⟩ := exists_face P.low.choices hP.angular w.bootstrap.one_broad
  refine ⟨w,af,k,G,fun aq => ?_⟩
  exact {
    dopt_pos := w.distortion_mem.1
    h_pos := w.h_mem.1
    ηopt_pos := w.threshold_mem.1
    one_le_Cbr := w.bootstrap.one_broad
    one_le_Copt := w.one_linear
    one_le_K := w.one_wave
    weight := w.weight_mem
    uniform := G.implication af k aq
    af_pos := haf
    records := hk
    traces := ⟨Real.le_coe_toNNReal _,Real.le_coe_toNNReal _⟩ }

end Curvature.Strategy.PrefixWaves
