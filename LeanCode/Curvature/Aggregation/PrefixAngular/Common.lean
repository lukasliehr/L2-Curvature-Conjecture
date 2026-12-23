import Curvature.Aggregation.PrefixAngular.Window
import Curvature.Aggregation.PrefixOptics.Charts

/-!
# The common buffer and the transported measures

`st:fd147-3:buffer`. The parameters of `D₀` and witnesses of the angular cap bounds determine a
threshold for `η`, a number `B` and the area bound `4πB²`. Below the threshold the product with
`u_-` is a prepared buffer at `(h,η)` with `h = C_bη`, `R_* = R` and `ι = χ₀`. The buffer
`[0,S] × B_{3R}` and the cutoff `ψ` of the geometry proposition belong to the same cutoff and phase,
at the constants `A = 2` and `C_𝒜 = 2√2`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open Metric (closedBall)
open NormalRecord (Multipliers)
open Optical
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Buffer (BufferInput PreparedBuffer outputCut)
open Optical.NormalData (Event plus minus)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- A prepared buffer on the product of `D₀`. It has the slab of the datum with the phases `u_-` and
`u_+`, the adapted frame and the cap of the datum, and no rough set. -/
structure IsCommon {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} (D : Domain C X) {h : ℝ}
    (B : PreparedBuffer C.buffer X.S h X.record.q.η C.seed.C) : Prop where
  slab : B.toBufferSlab = (uniform D).buffer minus
  increasing : ∀ q, B.u q = X.T.u minus q
  partner : B.plus = X.T.u plus
  frame : ∀ i q, B.frame.E i q = (X.record.datum.framed.e i.succ q).2
  cap : B.cap = X.record.datum.input
  smooth : B.rough = ∅

/-- The conclusions on the common buffer. The number `B` is `window C`. -/
structure WindowEstimates (C : DomainChoices p) {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) : Prop where
  /-- The area over `supp χ₀` on every section, the two cap times included. -/
  area : ∀ t ∈ Icc 0 X.S, ∀ (θ : Sphere) (v : ℝ),
    PhaseSlab.sectionArea X.phase t v θ (tsupport C.χ₀) ≤ ENNReal.ofReal (windowArea C)
  /-- The interval `I_f = [-B,B]` contains the phase on `supp χ₀` for all times and angles. -/
  levels : ∀ t ∈ Icc 0 X.S, ∀ x ∈ tsupport C.χ₀, ∀ θ : Sphere,
    X.T.u minus (t,x,θ) ∈ Icc (-window C) (window C)
  /-- `b^v f_p` and its differentials vanish on every face at a level outside `I_f`. -/
  vanish : ∀ (r : ℕ) (w : ℝ) (θ : Sphere), ∀ z ∉ Icc (-window C) (window C), ∀ q : Event,
    q.1 ∈ Icc 0 X.S → X.T.u minus (q.1,q.2,θ) = z →
      X.phase.b q θ ^ w * X.f r q θ = 0 ∧
      fderiv ℝ (fun q => X.phase.b q θ ^ w * X.f r q θ) q = 0 ∧
      diff (E := Space) (Time.Domain.closedInterval X.T.pos)
        (fun q => X.phase.b q θ ^ w * X.f r q θ) q = 0 ∧
      angularD (fun ν => X.phase.b q ν ^ w * X.f r q ν) θ = 0

variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    {D : Domain C X} {h : ℝ} {B : PreparedBuffer C.buffer X.S h X.record.q.η C.seed.C}

/-- The buffer proposition applies at `A = 2` and `C_𝒜 = 2√2` with the same phase, the cutoff
`ι = χ₀` and the radius `R`. Its cutoff is `ψ = χ_{5R/2,3R}`, and its set `𝒦 = [0,S] × B_{3R}`
contains both supports. -/
theorem IsCommon.geometry (H : IsCommon D B) :
    ∃ Q : BufferInput X.S C.buffer.par.Λ 2 C.seed.C (2*√2) X.record.q.η C.R,
      Q.toBufferSlab = (uniform D).buffer minus ∧ Q.ι = C.χ₀ ∧ outputCut C.R = C.ψ ∧
      tsupport C.χ₀ ⊆ closedBall 0 (3 * C.R) ∧ tsupport C.ψ ⊆ closedBall 0 (3 * C.R) := by
  have hR : 0 < C.R := C.ext.R_pos
  refine ⟨B.input,H.slab,rfl,rfl,(support_cutoff C.toBaseChoices).trans
    (Metric.closedBall_subset_closedBall (by linarith)),
      Buffer.cutoff_support (by positivity) (by linarith)⟩

/-- All conclusions on the common buffer. -/
theorem IsCommon.estimates (H : IsCommon D B) : WindowEstimates C X where
  area t ht θ v := by
    have h := buffer_area B ht θ v
    rw [H.slab] at h
    exact h
  levels t ht x hx θ := by
    rw [← H.increasing]
    exact abs_le.mp (buffer_bound B ht hx θ).1
  vanish r w θ z hz q hq hu := weight_differential X (fun hx => hz (by
    rw [← hu,← H.increasing]
    exact abs_le.mp (buffer_bound B hq hx θ).1)) r w θ

/-- The threshold for the common buffer. It follows the choices of `D₀`. -/
theorem small_cap (C : DomainChoices p) :
    C.Small fun X _ => X.record.q.η ≤ min 1 C.ηext ∧ X.record.capSize ≤ C.seed.threshold := by
  have h₁ := C.seed.threshold_mem.1
  have h₂ := C.ext_thresholds.1
  refine ⟨min (1/64) (min (min 1 C.ηext) C.seed.threshold),
    ⟨lt_min (by norm_num) (lt_min (lt_min one_pos h₂) h₁),min_le_left _ _⟩,fun X _ hX => ?_⟩
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp (hX.trans (min_le_right _ _))
  exact ⟨h₃,((X.initial.1.2.1.trans (X.initial.1.2.2.1.trans
    (X.initial.1.2.2.2.1.trans X.initial.1.2.2.2.2.1)))).trans h₄⟩

/-- The buffer of the optical estimates, at `h = C_bη`. -/
theorem exists_common {CA : ℝ} {k : RecordConstants} {Kf : ℝ} (E : OpticalEstimates C CA k Kf X D)
    (hη : X.record.q.η ≤ min 1 C.ηext) (hs : X.record.capSize ≤ C.seed.threshold) :
    ∃ B : PreparedBuffer C.buffer X.S (C.opticalCost CA * X.record.q.η) X.record.q.η C.seed.C,
      IsCommon D B := by
  have h₀ : 0 ≤ C.opticalCost CA * X.record.q.η :=
    (Domain.size_nonneg (X := X)).trans E.size.2
  exact ⟨preparedBuffer D ⟨h₀,E.size.1⟩ E.charts hη hs,rfl,
    buffer_phase (uniform D),rfl,fun _ _ => rfl,rfl,rfl⟩

/-- **Lemma** `st:fd147-3:buffer`. For every choice of the parameters of `D₀` and all witnesses of
the angular cap bounds, for sufficiently small inputs there is a prepared buffer at `(C_bη,η)` with
the choices of the prefix, `R_* = R` and `ι = χ₀`. The number `B`, the area bound and the threshold
precede the multipliers and the product. -/
theorem common_buffer (C : DomainChoices p) {εA CA : ℝ}
    (hA : AngularWitness C.low.choices.toPreparation εA CA) :
    (C.buffer.R = C.R ∧ C.buffer.ι = C.χ₀) ∧ C.Small fun X D =>
      (∃ B : PreparedBuffer C.buffer X.S (C.opticalCost CA * X.record.q.η) X.record.q.η C.seed.C,
        IsCommon D B) ∧
      (∃ Q : BufferInput X.S C.buffer.par.Λ 2 C.seed.C (2*√2) X.record.q.η C.R,
        Q.toBufferSlab = (uniform D).buffer minus ∧ Q.ι = C.χ₀ ∧ outputCut C.R = C.ψ ∧
        tsupport C.χ₀ ⊆ closedBall 0 (3 * C.R) ∧ tsupport C.ψ ⊆ closedBall 0 (3 * C.R)) ∧
      WindowEstimates C X := by
  obtain ⟨k,Kf,-,-,-,-,-,η₁,h₁,H₁⟩ := optical_charts C hA C.low.choices.seed.heat
  obtain ⟨η₂,h₂,H₂⟩ := small_cap C
  refine ⟨⟨rfl,rfl⟩,min η₁ η₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,fun X D hX => ?_⟩
  obtain ⟨h₃,h₄⟩ := H₂ X D (hX.trans (min_le_right _ _))
  obtain ⟨B,hB⟩ := exists_common (H₁ X D (hX.trans (min_le_left _ _))) h₃ h₄
  exact ⟨⟨B,hB⟩,hB.geometry,hB.estimates⟩

end Curvature.Aggregation.PrefixAngular
