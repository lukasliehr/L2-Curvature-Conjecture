import Curvature.Registration.Prefix.Source.Free

/-!
# The skew expansion of the first list

Steps 1–3 of `jet:source`. After the factor-three replacement
the first array is unrestricted. In its leading term the two
parts of the alternating pair give the same contraction after
exchanging the two dummy indices. Only the first curvature slot
of the second array is evaluated on the null generator.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word block)
open WeylArray (sign)
open Slots (SkewCoeffs skewLead lead jets)

theorem skew_identity (R : UnitSlab true) (J l : Word) {n : ℕ} (U : SkewCoeffs n)
    (a b c d : Slot) (p : R.M) :
    WeylArray.B (block (jets R p) J) (block (jets R p) l) a b c d =
      2 * (∑ q, sign q * contract R l q c d (fun m => lead (U q a b) m R) p) +
      (∑ q, sign q * contract R l q c d (fun m x =>
        entry R (J ++ [m,q,a,b]) x - skewLead U m q a b R x) p) := by
  let V := block (jets R p) l
  let W := block (jets R p) J
  let A (q m : Slot) := sign q * (multiplier R l q c d m p * lead (U q a b) m R p)
  let E (q m : Slot) := sign q * (multiplier R l q c d m p *
    (entry R (J ++ [m,q,a,b]) p - skewLead U m q a b R p))
  have hh (q m : Slot) :
      sign m * sign q * W m q a b * V m q c d = A q m + A m q + E q m := by
    have hv : V q m c d = -V m q c d := (Slots.weyl R p l).first q m c d
    change sign m * sign q * W m q a b * V m q c d =
      sign q * (sign m * V m q c d * lead (U q a b) m R p) +
      sign m * (sign q * V q m c d * lead (U m a b) q R p) +
      sign q * (sign m * V m q c d *
        (W m q a b - (lead (U q a b) m R p - lead (U m a b) q R p)))
    rw [hv]
    ring
  change WeylArray.B W V a b c d = _
  rw [WeylArray.B,Finset.sum_comm]
  simp only [hh,Finset.sum_add_distrib]
  rw [← WeylArray.sum_exchange A,← two_mul]
  simp only [A,E,contract,Finset.mul_sum]

def skewCost (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :=
  ‖(2:ℝ)‖ₑ * (4 * leadingCost j B C) + 4 * errorCost F ME B

theorem skewCost_finite (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :
    skewCost F ME j B C < ⊤ := by
  have := leadingCost_finite j B C
  have := errorCost_finite F ME B
  unfold skewCost
  finiteness

namespace Tests

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {N : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} {i : ι} {D : ℕ → ℝ} {B C : ℝ}
    (T : Tests N P i j ηE ME D B C)

include T in
theorem skew (J l : Word) (hn : J.length < j) (a b c d : Slot) :
    Bound (measure (P.I i))
      (fun p => WeylArray.B (block (jets (P.I i).cap.R p) J)
        (block (jets (P.I i).cap.R p) l) a b c d)
      (skewCost F ME j B C * term (P.I i) D J.length l.length) := by
  let R := (P.I i).cap.R
  obtain ⟨U,hU,hu⟩ := T.expansion.skew J J.length rfl hn
  let r (q m : Slot) (x : R.M) := entry R (J ++ [m,q,a,b]) x - skewLead U m q a b R x
  have ha := Bound.four fun q => (T.lead_bound l q c d hn (U := U q a b) (hU q a b)).signed q
  have he := Bound.four fun q =>
    (T.errors l q c d (n := J.length) (r := r q) (fun m => hu m q a b)).signed q
  refine (((ha.scale 2).add he).congr (fun p => (skew_identity R J l U a b c d p).symm)).mono ?_
  unfold skewCost
  exact le_of_eq (by rw [add_mul]; simp only [mul_assoc])

end Tests
end Curvature.Registration.Prefix.Source
