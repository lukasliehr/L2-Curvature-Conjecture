import Curvature.Aggregation.PrefixAngular.Broad
import Curvature.Optical.Buffer.Assembly.Choices

/-!
# The broad estimates and the original graph

`st:fd147-3:broad`. The parameters of `D₀` and witnesses of the angular cap bounds determine the
constants of the face records at distortion bound one, the lower bound `K_sh` of the graph constant
`K₀` and the lower bound `max{C_b,9·2⁶,2K_o',D,√Λ_g C,5C}` of the common ordinary constant `K_o`.
For all parameters of the angular assembly above these bounds the threshold of `η` is fixed before
the multipliers `C₀,M` and the product. The parameters exist for every number `C_cap` which
dominates the three cap rows and every `K_s ≥ max(K₀,Λ_g,√Λ_g C_cap)`, with the thresholds of the
sharp theorem at this `K_s`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (AssemblyChoices)
open Optical.InitialCap (InitialLapse angularThreshold angular_witness physicalCost
  physicalThreshold physical_witness)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Small inputs -/

section Small
variable {C : DomainChoices p} {P Q : ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε), Domain C X → Prop}

/-- Two properties of sufficiently small inputs hold together. -/
theorem small_both (h₁ : C.Small P) (h₂ : C.Small Q) : C.Small fun X D => P X D ∧ Q X D := by
  obtain ⟨a,ha,h₁⟩ := h₁
  obtain ⟨b,hb,h₂⟩ := h₂
  exact ⟨min a b,⟨lt_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩,fun X D hX =>
    ⟨h₁ X D (hX.trans (min_le_left _ _)),h₂ X D (hX.trans (min_le_right _ _))⟩⟩

/-- The size is below every positive number for sufficiently small inputs. -/
theorem small_below (C : DomainChoices p) {r : ℝ} (hr : 0 < r) :
    C.Small.{u} fun X _ => X.record.q.η ≤ r :=
  ⟨min (1/64) r,⟨lt_min (by norm_num) hr,min_le_left _ _⟩,fun _ _ hX =>
    hX.trans (min_le_right _ _)⟩

theorem small_mono (h : C.Small P) (H : ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C X), P X D → Q X D) : C.Small Q := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun X D hX => H X D (h X D hX)⟩

end Small

/-! ### The parameters -/

/-- The lower bound `max{C_b,9·2⁶,2K_o',D,√Λ C,5C}` of the common ordinary constant `K_o`, with the
constants `D,C,K_o'` of the face records. -/
def ordinaryBound (k : RecordConstants) (Λ : ℝ) : ℝ :=
  max k.ray (max (9 * 2^6) (max (2 * k.face) (max k.chart (max (√Λ * k.initial) (5 * k.initial)))))

theorem large_of_bound {k : RecordConstants} {Λ K : ℝ} (h : ordinaryBound k Λ ≤ K) :
    k.Large Λ K := by
  obtain ⟨h₁,h⟩ := max_le_iff.mp h
  obtain ⟨h₂,h⟩ := max_le_iff.mp h
  obtain ⟨h₃,h⟩ := max_le_iff.mp h
  obtain ⟨-,h⟩ := max_le_iff.mp h
  exact ⟨h₁,h₂,h₃,(max_le_iff.mp h).1,(max_le_iff.mp h).2⟩

/-- The parameters of the angular assembly exist with the exterior witnesses, the seed and the
profiles of the prefix for all numbers `I₀`, `K₀,K_o ≥ 1`, for every `C_cap ≥ 1` which dominates the
three cap rows and for **every** `K_s ≥ max(K₀,Λ_g,√Λ_g C_cap)`. The two sharp thresholds belong to
this `K_s`. -/
theorem exists_parameters (C : BaseChoices p) (I₀ : ℝ) {K₀ Ko Ccap Ks : ℝ} (hK : 1 ≤ K₀)
    (ho : 1 ≤ Ko) (hc : max 1 (3 * physicalCost C.low.choices.seed) ≤ Ccap)
    (hs : max K₀ (max C.ext.par.Λ (√C.ext.par.Λ * Ccap)) ≤ Ks) :
    ∃ P : AssemblyChoices p, P.toExteriorChoices = C.ext ∧ P.seed = C.low.choices.seed ∧
      P.I₀ = I₀ ∧ P.K₀ = K₀ ∧ P.Ko = Ko ∧ P.Ccap = Ccap ∧ P.Ks = Ks := by
  obtain ⟨h₀,η₀,B,hB⟩ := Bootstrap.SharpEstimate.prepared C.low.choices.seed
    (hK.trans ((le_max_left _ _).trans hs))
  let Q : InitialCap.CommonChoices p :=
    ⟨⟨C.ext,C.low.choices.seed⟩,I₀,K₀,hK,Ccap,(le_max_left _ _).trans hc⟩
  exact ⟨⟨⟨Q,Ko,ho,Ks,hs⟩,(le_max_right _ _).trans hc,h₀,η₀,B,hB,C.large⟩,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl⟩

/-- The number `C_cap = 1+10C_ph` with the constant `C_ph` of the physical cap rows is allowed. -/
theorem physical_allowed (C : BaseChoices p) : max 1 (3 * physicalCost C.low.choices.seed) ≤
    1 + 10 * physicalCost C.low.choices.seed := by
  have h := (physical_witness C.low.choices.seed).1
  exact max_le (by linarith) (by linarith)

/-! ### The lemma -/

/-- The conclusions of `st:fd147-3:broad` for the parameters `P` of the angular assembly, with
`h = C_bη`. The prepared buffer is not a part of them. -/
structure OriginalEstimates (P : AssemblyChoices p) {C : DomainChoices p} (CA : ℝ)
    (k : RecordConstants) {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε)
    (D : Domain C X) : Prop where
  /-- The face records on the labels of `D₀` at distortion bound one with the constant `C_br`. Their
  field `faces` contains the ordinary data on the angular chart at the size `max(32m,η)`. -/
  records : ∃ F : FaceRecords (atOne k) D.provisional.inputs, F.labels = D.labels
  /-- The broad input at `(K_o,Λ_g,S,h,η)` with its directional cap inequalities, and the graph part
  of the common cap at `(K₀,h,η)`. -/
  broad : Nonempty (BroadGraph P D (C.opticalCost CA * X.record.q.η))
  /-- The initial lapse is positive, tends to one and solves `Δ_{g(0)}n₀ = |k(0)|²n₀`. -/
  lapse : InitialLapse X.record.datum.input fun x => X.T.slab.n (0,x)
  /-- The two cap size tests, by the angular and by the physical threshold. -/
  tests : X.record.datum.input.d.η.toReal ≤ min (angularThreshold P.seed) X.record.q.η ∧
    X.record.datum.input.d.η.toReal ≤ physicalThreshold P.seed
  /-- `h ≤ K_oη`. -/
  size : C.opticalCost CA * X.record.q.η ≤ P.Ko * X.record.q.η
  /-- Both sizes are in the ranges of the sharp theorem at `K_s`. -/
  sharp : C.opticalCost CA * X.record.q.η ∈ Icc 0 (min (1/1000) P.hs) ∧ X.record.q.η ≤ P.ηs

/-- **Lemma** `st:fd147-3:broad`. The constants k and `K_sh` follow the parameters of `D₀` and the
cap witnesses. The assembly parameters P are arbitrary above the bounds, and the threshold of η
follows P and precedes `C₀,M` and the product. -/
theorem broad_original (C : DomainChoices p) {εA CA : ℝ}
    (hA : AngularWitness C.low.choices.toPreparation εA CA) :
    ∃ (k : RecordConstants) (Ksh : ℝ), k.broad = C.Cbr ∧ k.cap = max 1 CA ∧
      k.profiles = C.profile ∧ (atOne k).distortion = 1 ∧
      ∀ P : AssemblyChoices p, P.toExteriorChoices = C.ext → P.seed = C.low.choices.seed →
        max Ksh P.par.Λ ≤ P.K₀ → ordinaryBound (atOne k) P.par.Λ ≤ P.Ko →
          C.opticalCost CA ≤ P.Ko ∧ C.Small.{u} fun X D => OriginalEstimates P CA k X D := by
  obtain ⟨k,Kf,hb,hc,-,hq,hf,hE⟩ := optical_charts C hA C.profile
  refine ⟨k,sharpInput k Kf,hb,hc,hq,rfl,fun P hP hs hK ho => ?_⟩
  have hL := large_of_bound ho
  have hCb : C.opticalCost CA ≤ P.Ko := (ray_eq hb hc).symm.trans_le hL.ray
  have hpos : 0 < C.opticalCost CA := zero_lt_one.trans_le (C.opticalCost_bounds CA).1
  have hΛ : P.par.Λ = C.buffer.par.Λ := congrArg (·.par.Λ) hP
  have h₁ := (angular_witness P.seed).1.1
  have h₂ := (physical_witness P.seed).2.1
  refine ⟨hCb,small_mono (small_both hE (small_both
    (small_below C ((atOne k).broadThreshold_pos P.par.ellipticity hL)) (small_both
      (small_below C (lt_min h₁ h₂)) (small_below C
        (lt_min (div_pos P.sharp.ray.1 hpos) P.sharp.data.1)))))
          fun X D ⟨E,t₁,t₂,t₃⟩ => ?_⟩
  have h₀ : 0 ≤ X.record.q.η := sizes_eta.1
  have ha : X.record.datum.input.d.η.toReal ≤ X.record.q.η := D.provisional.inputs.input
  obtain ⟨t₄,t₅⟩ := le_min_iff.mp t₂
  obtain ⟨t₆,t₇⟩ := le_min_iff.mp t₃
  have t₈ : C.opticalCost CA * X.record.q.η ≤ P.hs := by
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp t₆
  exact ⟨E.records,exists_broadGraph E hb hc hf hΛ ((le_max_left _ _).trans hK) hL t₁,
    initial_lapse D,⟨le_min (ha.trans t₄) ha,ha.trans t₅⟩,mul_le_mul_of_nonneg_right hCb h₀,
    ⟨⟨mul_nonneg hpos.le h₀,le_min E.size.1 t₈⟩,t₇⟩⟩

end Curvature.Aggregation.PrefixAngular
