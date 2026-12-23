import Curvature.Aggregation.PrefixAngular.Normalized
import Curvature.Aggregation.PrefixAngular.Rows
import Curvature.Aggregation.PrefixData.Domain
import Curvature.Aggregation.PrefixData.Exterior
import Curvature.Optical.Buffer.SeedBound

/-!
# The prepared buffer of a selected prefix

For `st:fd147-3:buffer`. The product of a datum of `D₀` with the increasing phase `u_-` is a
prepared buffer at `(h,η)` as soon as the angular charts hold at the size `h ≤ 1/1000`, `η` is at
most `min(1,η_ext)` and the cap size is at most the threshold of the seed. The choices are those of
the prefix, so `R_* = R` and `ι = χ₀`. The slab, both phases, the frame and the cap are the ones of
the datum, the seed size is `C_seed` and the optional rough set is empty.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (BufferSlab PreparedBuffer coefMatrix)
open Optical.Lapse (Framed)
open Optical.NormalData (Seed plus minus)
open PrefixData
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The comparison constant of the exterior witnesses is `Λ_g = 2e²`. -/
theorem ratio_eq (C : DomainChoices p) : C.buffer.par.Λ = prefixConstant 1 :=
  C.par_eq.1.trans C.par_normal.2.1

section Datum
variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    (D : Domain C X)
include D

/-- The uniform bounds of the product at the comparison constant of the exterior witnesses. -/
theorem uniform : UniformDatum X.T C.buffer.par.Λ := by
  rw [ratio_eq]
  exact D.uniform

/-- A statement on the buffer slab of `u_-` at `2e²` holds at the constant of the witnesses. -/
theorem slab_property {P : ∀ {Λ : ℝ}, BufferSlab X.S Λ → Prop} (h : P (D.uniform.buffer minus)) :
    P ((uniform D).buffer minus) := by
  have key : ∀ (Λ : ℝ) (_ : Λ = prefixConstant 1) (H : UniformDatum X.T Λ), P (H.buffer minus) := by
    rintro _ rfl H
    exact h
  exact key _ (ratio_eq C) _

omit D in
/-- The increasing phase of the buffer is `u_-`. -/
theorem buffer_phase {Λ : ℝ} (H : UniformDatum X.T Λ) (q : ℝ × Space × Sphere) :
    (H.buffer minus).u q = X.T.u minus q := by
  change -(minus.val * X.T.u minus (q.1,q.2.1,q.2.2)) = _
  rw [show minus.val = (-1:ℝ) from rfl,neg_one_mul,neg_neg]

/-- The cap values of the two phases and of the normalized physical pair. -/
theorem cap_seed (x : Space) (θ : Sphere) : X.T.u minus (0,x,θ) =
    C.buffer.seed.U X.record.datum.input X.record.datum.threshold
      Initial.StripSelection.Frame.standard (x,θ) :=
  (D.provisional.inputs.capValues.incoming x θ).trans (congrFun (C.low.choices.U_eq _ _ _) (x,θ))

omit D in
theorem sizes_eta : 0 ≤ X.record.q.η ∧ X.record.q.m ≤ X.record.q.η :=
  ⟨X.initial.1.1.trans (X.initial.1.2.1.trans (X.initial.1.2.2.1.trans
    (X.initial.1.2.2.2.1.trans X.initial.1.2.2.2.2.1))),X.initial.1.2.2.2.2.1⟩

/-- **The common buffer.** The product with `u_-` and its partner `u_+` as a prepared buffer for the
choices of the prefix, at chart size `h`, smallness `η` and seed size `C_seed`. -/
def preparedBuffer {a : Seed} {h : ℝ} (hh : h ∈ Icc (0:ℝ) (1/1000))
    (H : AngularEstimates D.uniform a h) (hη : X.record.q.η ≤ min 1 C.ηext)
    (hs : X.record.capSize ≤ C.seed.threshold) :
    PreparedBuffer C.buffer X.S h X.record.q.η C.seed.C where
  toBufferSlab := (uniform D).buffer minus
  h_mem := hh
  η_nonneg := sizes_eta.1
  plus := X.T.u plus
  pair t ht x θ := (buffer_phase (uniform D) _).trans (X.initial.2 t ht x θ)
  frame := commonFrame X.record.datum.framed
  normalized := slab_property D (P := fun B => B.Normalized h) (normalized D.uniform H minus)
  aligned := {
    nonneg := zero_le_one.trans C.seed.one_le_C
    frame := D.isometry.frame _
    seed := fun x => by
      have hs' : X.record.datum.input.d.η.toReal ≤ C.seed.threshold :=
        (X.record.capSize_le.2.2.2 X.record.datum.s).trans_le hs
      have e : (fun z : Space × Sphere => ((uniform D).buffer minus).u (0,z.1,z.2) -
          ⟪z.1,(z.2 : Space)⟫) = fun z => C.buffer.seed.U X.record.datum.input
            X.record.datum.threshold Initial.StripSelection.Frame.standard z -
              ⟪z.1,(z.2 : Space)⟫ := funext fun z => by
        rw [buffer_phase,cap_seed D]
      rw [e]
      exact C.seed.remainder_le _ _ _ hs' x }
  cap := X.record.datum.input
  cap_size := X.record.datum.threshold
  metric₀ x := (congrArg coefMatrix (D.provisional.inputs.capValues.metric x)).trans
    (Framed.SignedPrefix.coef_form _)
  second₀ x := (congrArg coefMatrix (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext
    fun w => D.provisional.inputs.capValues.second x v w)).trans (Framed.SignedPrefix.coef_form _)
  seed₀ x θ := (buffer_phase (uniform D) _).trans (cap_seed D x θ)
  small := commonFrame_small sizes_eta.2 D.provisional.bounds.b3
    (le_trans (by simp only [add_assoc]; exact add_le_add le_rfl le_self_add)
      D.provisional.bounds.b4)
  η_le := hη.trans (min_le_right _ _)
  e := (X.exterior_records hη).choose
  exterior := exterior_bounds
    ((X.exterior_records hη).choose_spec.2.2 X.record.q.η (.inr rfl)).choose
  curvature t ht := riem_slice X.record.datum.framed (K := C.buffer.par.K)
    (sizes_eta.2.trans (le_mul_of_one_le_left sizes_eta.1 C.buffer.par.size))
    D.provisional.bounds.b1 ht
  rough := ∅
  rough_sub := empty_subset _

end Datum
end Curvature.Aggregation.PrefixAngular
