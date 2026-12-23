import Curvature.Aggregation.PreparedPrefix.Buffer
import Curvature.Optical.Buffer.SymbolEstimates

/-!
# The first three rows of the physical symbol bounds

For Lemma `st:fd147-1:angular`. The hypotheses are the symbol estimates of the records with
`C_sym` and with `C_wt` at the lapse power zero, and the partitioned bulk bound with `C_part` for
the amplitude `G_{-1}` without increments on the cap systems of the prefix. The sign of `c` and `dc`
has no effect on norms, and the two suprema over the angles are each at most the supremum of the
sum. This gives the row of `c` with `2C_sym`. The spatial derivatives of `b` and `N` give the second
row with `2C_sym`. At the lapse power zero the weight is `f_p`, also for `p = 0`, and its pointwise
and section bounds give the third row with `2C_wt`.
-/

open MeasureTheory Set
open scoped ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PhysicalInput.Buffer

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (AngularCap SameValues)
open Optical.PhaseSlab (amplitude slabVolume)
open Spectral (Datum annulus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : PhysicalChoices p} {S η h : ℝ} {D : PhysicalInput C S η} (K : D.Buffer h)

/-- The estimates in the hypotheses of Lemma `st:fd147-1:angular`. The symbol estimates hold for the
records at all frequencies with `C_sym` and with `C_wt` at the lapse power zero. The partitioned
bulk bound of `st:fd115-2:fixed-estimates` holds with `C_part` for `U = G_{-1}` and `k = 0`, at
every centre of the cap systems of the prefix and for every annular datum. -/
structure Estimates : Prop where
  symbols : ∃ Ca : ℝ → ℝ, Ca 0 = C.tests.wt ∧ ∀ j, (K.record j).SymbolEstimates C.tests.sym Ca
  partitioned : ∀ (j r : ℕ) (f : Space → ℂ), Datum (annulus (2^j)) f → ∀ ν ∈ (D.system j).Γ,
    eLpNorm ((K.record j).systemFamily (D.system j) ν f _
      ((K.record j).tensor ν 0 ((K.record j).Ga (-1) r))) 2 (slabVolume (K.record j).slab) ≤
        ENNReal.ofReal (C.tests.part * (K.record j).weight r * (D.system j).γ f ν)

/-! ### Norms and symbols of the two records -/

/-- The norms on own faces and sections agree for functions with the same values on the slab. -/
theorem norms (θ : Sphere) {F G : ℝ × Space → ℝ≥0∞}
    (hF : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → F q = G q) :
    D.opticalSlab.ownNorm 2 θ G = K.buffer.ownNorm 2 θ F ∧
      D.opticalSlab.secNorm 2 θ G = K.buffer.secNorm 2 θ F :=
  ⟨(K.samePhase.ownNorm (Q := K.buffer.toOpticalSlab) (Q' := D.opticalSlab) 2 θ hF).symm,
    (K.samePhase.secNorm (Q := K.buffer.toOpticalSlab) (Q' := D.opticalSlab) 2 θ hF).symm⟩

/-- The lengths of the slice gradients agree for functions with the same values on the slab. -/
theorem gradLength {f g : ℝ × Space → ℝ} (hf : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → f q = g q)
    {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    K.buffer.gradLength f q = D.opticalSlab.gradLength g q :=
  (K.slab.length hq _).trans (congrArg (D.datum.slab.length q) (K.slab.grad hq hf))

/-- The symbols `f_r` of the record are the ones of the prefix, `G_0 = f_r` and `G_{-1} = b⁻¹f_r`,
with the same size `e_r`. -/
theorem symbols_eq (j r : ℕ) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    (K.record j).Ga 0 r q θ = D.f r q θ ∧ (K.record j).Ga (-1) r q θ = D.amplitude r q θ ∧
      (K.record j).weight r = D.e r := by
  obtain ⟨h₁,-,-,h₂,-⟩ := K.fields hq θ
  have h₃ : (K.record j).f r q θ = D.f r q θ := by
    change K.P.ι q.2 * Optical.PhaseSlab.tau K.buffer.phase q θ * (K.buffer.b q θ - 1) ^ r = _
    rw [K.cutoff_eq,h₁,h₂]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [AngularCap.Ga,Real.rpow_zero,one_mul,h₃]
  · rw [AngularCap.Ga,Real.rpow_neg_one,h₃]
    exact congrArg (·⁻¹ * D.f r q θ) h₁
  · rw [AngularCap.weight,SignedPrefix.e,one_div,inv_pow,div_eq_mul_inv]

/-! ### The rows -/

/-- Two suprema of nonnegative terms are each at most the supremum of the sums. -/
private theorem double_sum {ι : Type*} {A : ℝ≥0∞} {a d : ι → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (H : A + ⨆ i, (a i + d i) ≤ ENNReal.ofReal B) :
    A + (⨆ i, a i) + ⨆ i, d i ≤ ENNReal.ofReal (2 * B) := by
  have h₁ : ⨆ i, a i ≤ ⨆ i, (a i + d i) := iSup_mono fun i => le_self_add
  have h₂ : ⨆ i, d i ≤ A + ⨆ i, (a i + d i) := (iSup_mono fun i => le_add_self).trans le_add_self
  rw [two_mul,ENNReal.ofReal_add hB hB]
  exact add_le_add ((add_le_add le_rfl h₁).trans H) (h₂.trans H)

variable {K} (H : K.Estimates)
include H

/-- `‖c‖_∞ + ‖c‖_own + ‖|dc|_T‖_own ≤ 2C_sym η`. -/
theorem Estimates.wave : D.supNorm (fun x θ => ‖D.wave x θ‖ₑ) +
    D.ownNorm (fun x θ => ‖D.wave x θ‖ₑ) + D.ownNorm (fun x θ =>
      ‖Optical.PhaseSlab.size D.datum.slab x (one (D.dwave x θ))‖ₑ) ≤
        ENNReal.ofReal (2 * C.tests.sym * η) := by
  obtain ⟨Ca,-,hs⟩ := H.symbols
  have h₀ : 0 ≤ C.tests.sym * η := mul_nonneg (hs 0).C_pos.le D.size.1.le
  have h₁ : D.supNorm (fun x θ => ‖D.wave x θ‖ₑ) =
      ⨆ q ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖amplitude K.buffer.phase q θ‖ₑ :=
    iSup_congr fun q => iSup_congr fun hq => iSup_congr fun θ => by
      rw [(K.fields hq.1 θ).2.2.2.2.1,enorm_neg]
  have h₂ : D.ownNorm (fun x θ => ‖D.wave x θ‖ₑ) =
      ⨆ θ, K.buffer.ownNorm 2 θ fun q => ‖amplitude K.buffer.phase q θ‖ₑ :=
    iSup_congr fun θ => (K.norms θ fun q hq => by
      rw [(K.fields hq θ).2.2.2.2.1,enorm_neg]).1
  have h₃ : D.ownNorm (fun x θ => ‖Optical.PhaseSlab.size D.datum.slab x (one (D.dwave x θ))‖ₑ) =
      ⨆ θ, K.buffer.ownNorm 2 θ fun q => ‖Optical.PhaseSlab.size K.buffer.slab q
        (one ((K.record 0).dAmplitude q θ))‖ₑ :=
    iSup_congr fun θ => (K.norms θ fun q hq => by
      have h : (K.record 0).dAmplitude q θ = -D.dwave q θ := (K.fields hq θ).2.2.2.2.2
      have hn : one (-D.dwave q θ) = -one (D.dwave q θ) := map_neg _ _
      rw [K.slab.size hq,h,hn,Optical.PhaseSlab.size_neg]).1
  rw [h₁,h₂,h₃,mul_assoc]
  exact double_sum h₀ (hs 0).amplitude_total

/-- `‖∇b‖_sec + ‖∇N‖_sec ≤ 2C_sym η` with the full slice derivatives. -/
theorem Estimates.gradients :
    D.secNorm (fun x θ => ‖D.opticalSlab.gradLength (fun q => D.b q θ) x‖ₑ) +
      D.secNorm (fun x θ => ‖Optical.PhaseSlab.size D.datum.slab x (two (D.normalGrad x θ))‖ₑ) ≤
        ENNReal.ofReal (2 * C.tests.sym * η) := by
  obtain ⟨Ca,-,hs⟩ := H.symbols
  have h₀ : 0 ≤ C.tests.sym * η := mul_nonneg (hs 0).C_pos.le D.size.1.le
  rw [mul_assoc,two_mul,ENNReal.ofReal_add h₀ h₀]
  refine add_le_add (iSup_le fun θ => ?_) (iSup_le fun θ => ?_)
  · rw [(K.norms θ fun q hq => congrArg enorm
      (K.gradLength (fun r hr => (K.fields hr θ).1) hq)).2]
    exact (hs 0).b_space θ
  · have h₁ (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
        (K.record 0).normalGrad q θ = D.normalGrad q θ := by
      have h₂ : Optical.PhaseSlab.covE K.buffer.slab q (fun q => K.buffer.N q θ) =
          Optical.PhaseSlab.covE D.datum.slab q fun q => D.N q θ :=
        K.slab.covE hq fun r hr => (K.fields hr θ).2.1
      change (K.buffer.slab.slice q).bilinearComp ((Optical.PhaseSlab.covE K.buffer.slab q
        fun q => K.buffer.N q θ).comp _) _ = _
      rw [h₂,K.slab.slice hq]
      rfl
    rw [(K.norms θ (F := fun q => ‖Optical.PhaseSlab.size K.buffer.slab q
      (two ((K.record 0).normalGrad q θ))‖ₑ) fun q hq => by rw [K.slab.size hq,h₁ q hq]).2]
    exact (hs 0).normal_space θ

/-- `‖f_r‖_∞ + ‖∇f_r‖_sec ≤ 2C_wt e_r` for every `r ≥ 0`. -/
theorem Estimates.weight (r : ℕ) : D.supNorm (fun x θ => ‖D.f r x θ‖ₑ) +
    D.secNorm (fun x θ => ‖D.opticalSlab.gradLength (fun q => D.f r q θ) x‖ₑ) ≤
      ENNReal.ofReal (2 * C.tests.wt * D.e r) := by
  obtain ⟨Ca,hC,hs⟩ := H.symbols
  have hm : (0:ℝ) ∈ C.capChoices.powers := C.capChoices.zero_mem
  have h₀ : 0 ≤ C.tests.wt * D.e r := by
    rw [← hC]
    exact mul_nonneg ((hs 0).Ca_pos 0 hm).le (D.e_pos r).le
  have hw (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) := K.symbols_eq 0 r hq θ
  have he : (K.record 0).weight r = D.e r := (hw (0,0) (left_mem_Icc.mpr D.datum.pos.le)
    ⟨Sobolev.axis 0,by simp⟩).2.2
  rw [mul_assoc,two_mul,ENNReal.ofReal_add h₀ h₀]
  refine add_le_add (iSup₂_le fun q hq => iSup_le fun θ => ?_) (iSup_le fun θ => ?_)
  · change ‖D.f r q θ‖ₑ ≤ _
    rw [← (hw q hq.1 θ).1,Real.enorm_eq_ofReal_abs,← hC,← he]
    exact ENNReal.ofReal_le_ofReal ((hs 0).weight_le 0 hm r q hq.1 θ)
  · rw [(K.norms θ fun q hq => congrArg enorm
      (K.gradLength (fun r hr => (hw r hr θ).1) hq)).2,← hC,← he]
    exact (hs 0).weight_space 0 hm r θ

end Curvature.Aggregation.PhysicalInput.Buffer
