import Curvature.Extension.Classical.Pairs

/-!
# Reversing the second slots

The involutions in Lemma 42.5 and Proposition 42.6 preserve the norms
of the seed, source, correction and joint input spaces.
-/

open Filter MeasureTheory Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E F : Type*}

def reversePair [Neg F] (u : Pair E F) : Pair E F := WithLp.toLp 2 (u.fst, -u.snd)

theorem reversePair_involutive [InvolutiveNeg F] :
    Function.Involutive (reversePair (E := E) (F := F)) := by
  intro u
  change WithLp.toLp 2 (u.fst, - -u.snd) = u
  rw [neg_neg]
  rfl

theorem norm_reversePair [NormedAddCommGroup E] [NormedAddCommGroup F] (u : Pair E F) :
    ‖reversePair u‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2 u]
  change Real.sqrt (‖u.fst‖ ^ 2 + ‖-u.snd‖ ^ 2) = _
  rw [norm_neg]

def signY (u : Y) := reversePair u
def signP (u : P) := reversePair u

@[simp] theorem signP_fst (u : P) : (signP u).fst = u.fst := rfl
@[simp] theorem signP_snd (u : P) : (signP u).snd = -u.snd := rfl
@[simp] theorem signY_fst (u : Y) : (signY u).fst = u.fst := rfl
@[simp] theorem signY_snd (u : Y) : (signY u).snd = -u.snd := rfl

def signCorrection (z : Correction) : Correction :=
  ⟨signP z.val, by
    change traceMap (signP z.val) = 0
    have hz : traceMap z.val = 0 := z.property
    change mapField (orderedLayout 1) (-3/2) traceSym (-z.val.snd) = 0
    rw [map_neg, neg_eq_zero]
    exact hz⟩

def signInput (u : Input) : Input := WithLp.toLp 1 (signCorrection u.fst, signP u.snd)

@[simp] theorem signCorrection_val (z : Correction) : (signCorrection z).val = signP z.val := rfl
@[simp] theorem signInput_fst (u : Input) : (signInput u).fst = signCorrection u.fst := rfl
@[simp] theorem signInput_snd (u : Input) : (signInput u).snd = signP u.snd := rfl

@[simp] theorem signP_signP (u : P) : signP (signP u) = u := reversePair_involutive u
@[simp] theorem signY_signY (u : Y) : signY (signY u) = u := reversePair_involutive u
@[simp] theorem signCorrection_signCorrection (z : Correction) :
    signCorrection (signCorrection z) = z := Subtype.ext (signP_signP _)
@[simp] theorem signInput_signInput (u : Input) : signInput (signInput u) = u := by
  change WithLp.toLp 1 (signCorrection (signCorrection u.fst), signP (signP u.snd)) = u
  rw [signCorrection_signCorrection, signP_signP]
  rfl

@[simp] theorem norm_signP (u : P) : ‖signP u‖ = ‖u‖ := norm_reversePair _
@[simp] theorem norm_signY (u : Y) : ‖signY u‖ = ‖u‖ := norm_reversePair _
@[simp] theorem norm_signCorrection (z : Correction) :
    ‖signCorrection z‖ = ‖z‖ := norm_signP _
@[simp] theorem norm_signInput (u : Input) : ‖signInput u‖ = ‖u‖ := by
  rw [input_norm, signInput_fst, signInput_snd, norm_signP, norm_signCorrection, ← input_norm]

theorem Space.repr_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ι : Type} [Fintype ι] {L : Layout s ι} {ν : ℝ} (u : Space L E ν) :
    (-u).repr =ᵐ[vol ⊤] -u.repr := by
  simpa only [neg_one_smul] using Space.repr_smul (-1) u

end Curvature.Extension.Classical
