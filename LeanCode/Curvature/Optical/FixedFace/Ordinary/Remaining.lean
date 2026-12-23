import Curvature.Optical.FixedFace.Ordinary.Absorption

/-!
# The rows of the null lapse and of `b⁻¹τ` in norms

For `st:first-optical:fixed-ordinary:energy`. The remaining terms follow from the estimates of the
zero order fields, of `d_Pτ` and of μ. The function `B b-bν` is transported with coefficient zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint)
open NormalizedPhase.Interval
open Planar (Base strip)
open Sharp.Frame (SlabField Smooth)

/-- Caps of a field bounded by two others. -/
theorem cap_add {ι : Type*} {K : ℝ} {s : ι → ℝ} (H : ∀ i, PlaneEnergy K (s i)) {r r₁ r₂ : ℕ}
    {w : ι → ℝ≥0∞} {F : ι → SlabField 0 r} {F₁ : ι → SlabField 0 r₁} {F₂ : ι → SlabField 0 r₂}
    (h₁ : ∀ i, Smooth (s i) (F₁ i)) (h₂ : ∀ i, Smooth (s i) (F₂ i)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ∀ z ∈ strip (s i), (H i).length (F i) z ≤
      A * ((H i).length (F₁ i) z + (H i).length (F₂ i) z))
    (hc₁ : (fun i => (H i).cap (F₁ i) 2) ≲ w) (hc₂ : (fun i => (H i).cap (F₂ i) 2) ≲ w) :
    (fun i => (H i).cap (F i) 2) ≲ w := by
  refine Dominated.trans (.of_real A fun i => ?_) (hc₁.add hc₂)
  have h₀ : (0:ℝ) ∈ Icc 0 (s i) := left_mem_Icc.mpr (H i).time.1.le
  have m₁ : AEStronglyMeasurable (fun x => (H i).length (F₁ i) (0,x)) ((H i).area 0) :=
    (RaySup.slice ((H i).length_continuous (h₁ i)) h₀).aestronglyMeasurable
  have m₂ : AEStronglyMeasurable (fun x => (H i).length (F₂ i) (0,x)) ((H i).area 0) :=
    (RaySup.slice ((H i).length_continuous (h₂ i)) h₀).aestronglyMeasurable
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_add_le m₁ m₂ one_le_two) _)
  refine le_trans (eLpNorm_mono fun x => ?_) ((eLpNorm_const_smul_le (c := A)
    (f := (fun x => (H i).length (F₁ i) (0,x)) + fun x => (H i).length (F₂ i) (0,x))).trans_eq
      (by rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hA]))
  rw [Real.norm_eq_abs,abs_of_nonneg ((H i).zero_le_length _ _)]
  exact (h i (0,x) ⟨h₀,mem_univ x⟩).trans (le_abs_self _)

/-- The time supremum of a field bounded by one other. -/
theorem ray_scale {ι : Type*} {K : ℝ} {s : ι → ℝ} (H : ∀ i, PlaneEnergy K (s i)) {r r₁ : ℕ}
    {w : ι → ℝ≥0∞} {F : ι → SlabField 0 r} {F₁ : ι → SlabField 0 r₁}
    (h₁ : ∀ i, Smooth (s i) (F₁ i)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ∀ z ∈ strip (s i), (H i).length (F i) z ≤ A * (H i).length (F₁ i) z)
    (hs : (fun i => (H i).S (F₁ i)) ≲ w) : (fun i => (H i).S (F i)) ≲ w :=
  ray_add H h₁ h₁ hA (fun i z hz => (h i z hz).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((H i).zero_le_length _ _)) hA)) hs hs

theorem OrdinaryFace.trace_bulk {S Λ η K v s h : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K}
    (F : OrdinaryFace C v s h) :
    (C.plane v F.time).bulk (C.onFace v C.tau) ⊤ ≤ ENNReal.ofReal (h + K*η) :=
  (le_add_right (le_add_left (le_refl _))).trans F.energies

namespace Datum

variable {K Λ : ℝ} (d : Datum K Λ)

def lapse : SlabField 0 0 := d.C.onFace d.v (b d.B d.C.U)
def lapseSlope : SlabField 0 1 := d.C.sectionGradient d.v (b d.B d.C.U)
def incomingLapse : SlabField 0 0 := d.C.onFace d.v d.C.incomingLapse
def incomingTrace : SlabField 0 0 := d.C.onFace d.v d.C.incomingTrace
def symbol : SlabField 0 0 := d.C.onFace d.v d.C.symbol
def quotient : SlabField 0 0 := d.C.onFace d.v d.C.quotient
def quotientSlope : SlabField 0 1 := d.C.sectionGradient d.v d.C.quotient
def incomingQuotient : SlabField 0 0 := d.C.onFace d.v fun p =>
  fderivWithin ℝ d.C.quotient (Lapse.slab d.S) p (Lbar d.B d.C.U p)

theorem lapse_smooth : Smooth d.s d.lapse := d.C.onFace_smooth d.v d.face.time d.C.b_contDiff
theorem lapseSlope_smooth : Smooth d.s d.lapseSlope :=
  d.C.sectionGradient_smooth d.v d.face.time d.C.b_contDiff
theorem incomingLapse_smooth : Smooth d.s d.incomingLapse :=
  d.C.onFace_smooth d.v d.face.time d.C.incomingLapse_smooth
theorem incomingTrace_smooth : Smooth d.s d.incomingTrace :=
  d.C.onFace_smooth d.v d.face.time d.C.incomingTrace_smooth
theorem symbol_smooth : Smooth d.s d.symbol :=
  d.C.onFace_smooth d.v d.face.time d.C.symbol_smooth

theorem trace_bound (hK : 1 ≤ K) {z : Base} (hz : z ∈ strip d.s) :
    |d.C.tau (d.C.faceIn d.v z)| ≤ 1+K := by
  have h : d.plane.bulk d.trace ⊤ ≤ ENNReal.ofReal (d.h + K*d.η) := d.face.trace_bulk
  have h' : d.h + K*d.η ≤ 1+K := add_le_add (d.face.small.2.trans (by norm_num))
    (mul_le_of_le_one_right (zero_le_one.trans hK) d.B.range.2)
  rw [← d.C.length_value d.v d.face.time hz]
  exact (le_abs_self _).trans (d.plane.bound (d.plane.length_continuous d.trace_smooth)
    (by linarith only [hK]) (h.trans (ENNReal.ofReal_le_ofReal h')) hz)

theorem quotientSlope_length (hK : 1 ≤ K) {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length d.quotientSlope z ≤ 2 * √K * d.plane.length d.traceSlope z +
      2 * (√K ^ 2 * (1+K)) * d.plane.length d.lapseSlope z := by
  have h := d.C.bound_one d.v d.face.time hz
    (R := fun p => AngularGeometry.one (d.B.dx d.C.quotient p))
      (M := √K * d.plane.length d.traceSlope z +
        √K ^ 2 * (1+K) * d.plane.length d.lapseSlope z) fun i => ?_
  · refine le_trans h (le_of_eq ?_)
    ring
  have h₁ := d.C.slope_entry d.v d.face.time hz i
  have h₂ := d.C.entry_one d.v d.face.time hz
    (fun p => AngularGeometry.one (d.B.dx (b d.B d.C.U) p)) i
  refine (d.C.quotient_bound d.v d.face.time hz (d.trace_bound hK hz) (0,_)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg K))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem transportedQuotient_length (hK : 1 ≤ K) {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length (d.plane.DL d.quotient) z ≤ √K * d.plane.length (d.plane.DL d.trace) z +
      √K ^ 2 * (1+K) * d.plane.length (d.plane.DL d.lapse) z := by
  have h₁ := d.C.DL_length d.v d.face.time d.C.tau_smooth hz
  have h₂ := d.C.DL_length d.v d.face.time d.C.b_contDiff hz
  have h₃ := d.C.DL_length d.v d.face.time d.C.quotient_smooth hz
  refine h₃.trans_le ((d.C.quotient_bound d.v d.face.time hz (d.trace_bound hK hz) _).trans_eq ?_)
  exact congrArg₂ (fun x y => √K * x + √K ^ 2 * (1+K) * y) h₁.symm h₂.symm

theorem incomingQuotient_length (hK : 1 ≤ K) {z : Base} (hz : z ∈ strip d.s) :
    d.plane.length d.incomingQuotient z ≤ √K * d.plane.length d.incomingTrace z +
      √K ^ 2 * (1+K) * d.plane.length d.incomingLapse z := by
  have h₁ := d.C.length_value d.v d.face.time hz d.C.incomingTrace
  have h₂ := d.C.length_value d.v d.face.time hz d.C.incomingLapse
  have h₃ := d.C.length_value d.v d.face.time hz fun p =>
    fderivWithin ℝ d.C.quotient (Lapse.slab d.S) p (Lbar d.B d.C.U p)
  refine h₃.trans_le ((d.C.quotient_bound d.v d.face.time hz (d.trace_bound hK hz) _).trans_eq ?_)
  exact congrArg₂ (fun x y => √K * x + √K ^ 2 * (1+K) * y) h₁.symm h₂.symm

end Datum

end Curvature.Optical.FixedFace
