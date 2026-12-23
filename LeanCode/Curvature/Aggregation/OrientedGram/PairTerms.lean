import Curvature.Aggregation.OrientedGram.ProductIdentity

/-!
# The identities for one ordered pair of frequencies

For Lemma `st:p1-adjoint:identity`. For two angles `ω, ω'` with radii `λ, λ'` the input `aa'FG` and
the terms of the two expanded bulk terms
`c₊((LF)G + F L'G + F U(G) + qF N'G + (τ - Lq/q)FG)` and
`C((VF)U(G) + q(NF)U(G) + (LF)U(G) + F U(L'G) + F[L',U]G + (τ' - d' - 2L'q/q)F U(G))`
are functions on the closed slab. The divergence identities of the two null currents hold at every
point of it. On `[0,S] × ℝ³`, with `F = 0` off a compact set of the space, they are integrated over
the whole slab, with the traces `c₊FG` and `C F U(G)` on the two faces.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume sliceVolume)
open Slab (side)

/-! ### The terms -/

section Terms

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (q : Event)
    (θ θ' : Sphere) (l l' : ℝ) (F G : Event → ℂ)

/-- The oscillating factor `e^{iΦ}` with `Φ = λu_ω - λ'u_ω'`. -/
def oscillation : ℂ := Complex.exp (Complex.I * (Canonical.Φ P q θ θ' l l' : ℂ))

/-- The input `aa'FG`. -/
def inputTerm : ℂ := ((Canonical.a P q θ * Canonical.a P q θ' : ℝ) : ℂ) * (F q * G q)

/-- The coefficient `τ - Lq/q`. -/
def firstCoefficient : ℝ := PhaseSlab.tau P q θ -
  diff J (fun p => Canonical.q P p θ θ') q (P.L q θ) / Canonical.q P q θ θ'

/-- The coefficient `τ' - d' - 2L'q/q`. -/
def secondCoefficient : ℝ := PhaseSlab.tau P q θ' - (P.jet q θ').d -
  2 * diff J (fun p => Canonical.q P p θ θ') q (P.L q θ') / Canonical.q P q θ θ'

/-- The five terms of `c₊((LF)G + F L'G + F U(G) + qF N'G + (τ - Lq/q)FG)`. -/
def firstTerm : Fin 5 → ℂ :=
  ![Canonical.cPlus P q θ θ' l' * (diff J F q (P.L q θ) * G q),
    Canonical.cPlus P q θ θ' l' * (F q * diff J G q (P.L q θ')),
    Canonical.cPlus P q θ θ' l' * (F q * Canonical.pairD P q θ θ' G),
    Canonical.cPlus P q θ θ' l' * ((Canonical.q P q θ θ' : ℂ) * F q *
      diff J G q ((0:ℝ),PhaseSlab.normal P q θ')),
    Canonical.cPlus P q θ θ' l' * ((firstCoefficient P q θ θ' : ℂ) * (F q * G q))]

/-- The six terms of
`C((VF)U(G) + q(NF)U(G) + (LF)U(G) + F U(L'G) + F[L',U]G + (τ' - d' - 2L'q/q)F U(G))`. -/
def secondTerm : Fin 6 → ℂ :=
  ![(Canonical.cPair P q θ θ' l l' : ℂ) * (diff J F q ((0:ℝ),Canonical.V P q θ θ') *
      Canonical.pairD P q θ θ' G),
    (Canonical.cPair P q θ θ' l l' : ℂ) * ((Canonical.q P q θ θ' : ℂ) *
      diff J F q ((0:ℝ),PhaseSlab.normal P q θ) * Canonical.pairD P q θ θ' G),
    (Canonical.cPair P q θ θ' l l' : ℂ) * (diff J F q (P.L q θ) * Canonical.pairD P q θ θ' G),
    (Canonical.cPair P q θ θ' l l' : ℂ) *
      (F q * Canonical.pairD P q θ θ' fun p => diff J G p (P.L p θ')),
    (Canonical.cPair P q θ θ' l l' : ℂ) * (F q * diff J G q (bracket P q θ θ')),
    (Canonical.cPair P q θ θ' l l' : ℂ) *
      ((secondCoefficient P q θ θ' : ℂ) * (F q * Canonical.pairD P q θ θ' G))]

/-- The sum of the five terms is the bulk term of the first identity. -/
theorem firstTerm_sum : ∑ i, firstTerm P q θ θ' l' F G i = Canonical.cPlus P q θ θ' l' *
    (diff J F q (P.L q θ) * G q + F q * diff J G q (P.L q θ') +
      F q * Canonical.pairD P q θ θ' G +
      (Canonical.q P q θ θ' : ℂ) * F q * diff J G q ((0:ℝ),PhaseSlab.normal P q θ') +
      (firstCoefficient P q θ θ' : ℂ) * (F q * G q)) := by
  simp only [Fin.sum_univ_five,firstTerm,Matrix.cons_val]
  ring

/-- The sum of the six terms is the bulk term of the second identity. -/
theorem secondTerm_sum : ∑ i, secondTerm P q θ θ' l l' F G i = (Canonical.cPair P q θ θ' l l' : ℂ) *
    (diff J F q ((0:ℝ),Canonical.V P q θ θ') * Canonical.pairD P q θ θ' G +
      (Canonical.q P q θ θ' : ℂ) * diff J F q ((0:ℝ),PhaseSlab.normal P q θ) *
        Canonical.pairD P q θ θ' G +
      diff J F q (P.L q θ) * Canonical.pairD P q θ θ' G +
      F q * Canonical.pairD P q θ θ' (fun p => diff J G p (P.L p θ')) +
      F q * diff J G q (bracket P q θ θ') +
      (secondCoefficient P q θ θ' : ℂ) * (F q * Canonical.pairD P q θ θ' G)) := by
  simp only [Fin.sum_univ_six,secondTerm,Matrix.cons_val]
  ring

end Terms

/-! ### The pointwise identities -/

section Pointwise

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) {q : Event}
    {θ θ' : Sphere} {l l' : ℝ} {F G : Event → ℂ}
    (hF : ContDiffOn ℝ ∞ F (side J.carrier Space)) (hG : ContDiffOn ℝ ∞ G (side J.carrier Space))
    (h₀ : ∀ p : Event, p.1 ∈ J.carrier → Canonical.q P p θ θ' ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0)
include hF hG h₀ hl hl'

theorem oscillation_smooth :
    ContDiffOn ℝ ∞ (fun p => oscillation P p θ θ' l l' * Canonical.flux₁ P p θ θ' l' F G)
      (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun p => oscillation P p θ θ' l l' * Canonical.flux₂ P p θ θ' l l' F G)
      (side J.carrier Space) := by
  have h : ContDiffOn ℝ ∞ (fun p => oscillation P p θ θ' l l') (side J.carrier Space) :=
    Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (phase_contDiff P θ θ' l l')))
  obtain ⟨h₁,h₂,-,-⟩ := currents_smooth P hF hG h₀ hl hl'
  exact ⟨h.mul h₁,h.mul h₂⟩

variable (hq : q ∈ side J.carrier Space)
include hq

/-- `Div₄(e^{iΦ}J₁) = e^{iΦ}(aa'FG - B₁)` for `J₁ = -c₊FG L`, with the sum `B₁` of the five terms,
at every point of the closed slab. -/
theorem first_pointwise : complexDivergence D (fun p => Canonical.complexVector
    (-(oscillation P p θ θ' l l' * Canonical.flux₁ P p θ θ' l' F G)) (P.L p θ)) q =
      oscillation P q θ θ' l l' *
        (inputTerm P q θ θ' F G - ∑ i, firstTerm P q θ θ' l' F G i) := by
  obtain ⟨hz,-⟩ := oscillation_smooth P hF hG h₀ hl hl'
  obtain ⟨h₁,h₂,-,-⟩ := currents_smooth P hF hG h₀ hl hl'
  have dF := point_differentiable hq hF
  have dG := point_differentiable hq hG
  have dΦ := point_differentiable hq (phase_contDiff P θ θ' l l')
  have dR := point_differentiable hq h₁
  have de : DifferentiableWithinAt ℝ (fun p => oscillation P p θ θ' l l')
      (side J.carrier Space) q := ((complex_differentiable dΦ).const_mul Complex.I).cexp
  have dc : DifferentiableWithinAt ℝ (fun p => Canonical.cPlus P p θ θ' l')
      (side J.carrier Space) q := by
    obtain ⟨-,-,hQ,ha⟩ := pair_fields_smooth P θ θ'
    have h := (complex_differentiable (point_differentiable hq ha)).const_mul Complex.I
    have h' := (complex_differentiable ((point_differentiable hq hQ).const_mul l')).inv
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hl' (h₀ q hq.1)))
    exact (h.mul h').congr_of_eventuallyEq (.of_forall fun p => div_eq_mul_inv _ _)
      (div_eq_mul_inv _ _)
  have e₁ : diff J (fun p => oscillation P p θ θ' l l') q (P.L q θ) = oscillation P q θ θ' l l' *
      (Complex.I * ((l' * Canonical.a P q θ' * Canonical.q P q θ θ' : ℝ) : ℂ)) := by
    rw [← (phase_rays P (θ := θ) (θ' := θ') (l := l) (l' := l') hq.1).1]
    exact factor_deriv hq dΦ _
  have e₂ : diff J (fun p => Canonical.flux₁ P p θ θ' l' F G) q (P.L q θ) =
      Canonical.cPlus P q θ θ' l' * (F q * diff J G q (P.L q θ) + diff J F q (P.L q θ) * G q) +
        diff J (fun p => Canonical.cPlus P p θ θ' l') q (P.L q θ) * (F q * G q) := by
    rw [← deriv_product hq dF dG]
    exact deriv_product hq dc (dF.mul dG) _
  have e₃ : diff J G q (P.L q θ) = diff J G q (P.L q θ') + Canonical.pairD P q θ θ' G +
      (Canonical.q P q θ θ' : ℂ) * diff J G q ((0:ℝ),PhaseSlab.normal P q θ') := by
    conv_lhs => rw [(null_exchange P q θ θ').1]
    rw [map_add,map_add,map_smul,Complex.real_smul]
    rfl
  have e₄ : diff J (fun p => -(oscillation P p θ θ' l l' * Canonical.flux₁ P p θ θ' l' F G)) q
      (P.L q θ) = -(oscillation P q θ θ' l l' * diff J (fun p => Canonical.flux₁ P p θ θ' l' F G) q
        (P.L q θ) + diff J (fun p => oscillation P p θ θ' l l') q (P.L q θ) *
          Canonical.flux₁ P q θ θ' l' F G) := by
    rw [← deriv_product hq de dR]
    exact DFunLike.congr_fun ((point_differentiable hq hz).hasFDerivWithinAt.neg.fderivWithin
      (Buffer.side_unique J q hq)) _
  have e₅ : Canonical.cPlus P q θ θ' l' *
      ((l' * Canonical.a P q θ' * Canonical.q P q θ θ' : ℝ) : ℂ) =
        Complex.I * ((Canonical.a P q θ * Canonical.a P q θ' : ℝ) : ℂ) := by
    have h₁ : (Canonical.q P q θ θ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h₀ q hq.1)
    have h₂ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
    rw [Canonical.cPlus]
    push_cast
    field_simp
  obtain ⟨e₆,-⟩ := null_divergence_value P θ hq.1
  rw [complexDivergence_smul hz.neg (P.smooth_L (mem_univ θ)) hq,e₆,e₄,e₁,e₂,
    (coefficient_derivs P (l := l) hq (h₀ q hq.1) _).1,e₃,firstTerm_sum,inputTerm,firstCoefficient,
    Canonical.flux₁]
  push_cast at e₅ ⊢
  linear_combination (-(oscillation P q θ θ' l l' * Complex.I * (F q * G q))) * e₅ -
    oscillation P q θ θ' l l' * (F q * G q) * (Canonical.a P q θ : ℂ) * (Canonical.a P q θ' : ℂ) *
      Complex.I_sq

/-- `Div₄(e^{iΦ}J₂) = e^{iΦ}(c₊F U(G) - B₂)` for `J₂ = -C F U(G) L'`, with the sum `B₂` of the six
terms, at every point of the closed slab. -/
theorem second_pointwise : complexDivergence D (fun p => Canonical.complexVector
    (-(oscillation P p θ θ' l l' * Canonical.flux₂ P p θ θ' l l' F G)) (P.L p θ')) q =
      oscillation P q θ θ' l l' *
        (firstTerm P q θ θ' l' F G 2 - ∑ i, secondTerm P q θ θ' l l' F G i) := by
  obtain ⟨-,hz⟩ := oscillation_smooth P hF hG h₀ hl hl'
  obtain ⟨-,h₂,-,-⟩ := currents_smooth P hF hG h₀ hl hl'
  obtain ⟨-,hU,hQ,-⟩ := pair_fields_smooth P θ θ'
  have dF := point_differentiable hq hF
  have dΦ := point_differentiable hq (phase_contDiff P θ θ' l l')
  have dR := point_differentiable hq h₂
  have de : DifferentiableWithinAt ℝ (fun p => oscillation P p θ θ' l l')
      (side J.carrier Space) q := ((complex_differentiable dΦ).const_mul Complex.I).cexp
  have dU : DifferentiableWithinAt ℝ (fun p => Canonical.pairD P p θ θ' G)
      (side J.carrier Space) q :=
    point_differentiable hq ((hG.fderivWithin (Buffer.side_unique J) (by simp)).clm_apply
      (contDiffOn_const.prodMk hU))
  have dc : DifferentiableWithinAt ℝ (fun p => (Canonical.cPair P p θ θ' l l' : ℂ))
      (side J.carrier Space) q := by
    have h := ((point_differentiable hq hQ).pow 2).const_mul (l * l')
    have h' := (h.inv (mul_ne_zero (mul_ne_zero hl hl') (pow_ne_zero 2 (h₀ q hq.1))))
    exact complex_differentiable (h'.congr_of_eventuallyEq (.of_forall fun p => one_div _)
      (one_div _))
  have e₁ : diff J (fun p => oscillation P p θ θ' l l') q (P.L q θ') = oscillation P q θ θ' l l' *
      (Complex.I * ((-(l * Canonical.a P q θ * Canonical.q P q θ θ') : ℝ) : ℂ)) := by
    rw [← (phase_rays P (θ := θ) (θ' := θ') (l := l) (l' := l') hq.1).2]
    exact factor_deriv hq dΦ _
  have e₂ : diff J (fun p => Canonical.flux₂ P p θ θ' l l' F G) q (P.L q θ') =
      (Canonical.cPair P q θ θ' l l' : ℂ) * (F q * diff J (fun p => Canonical.pairD P p θ θ' G) q
        (P.L q θ') + diff J F q (P.L q θ') * Canonical.pairD P q θ θ' G) +
        diff J (fun p => (Canonical.cPair P p θ θ' l l' : ℂ)) q (P.L q θ') *
          (F q * Canonical.pairD P q θ θ' G) := by
    rw [← deriv_product hq dF dU]
    exact deriv_product hq dc (dF.mul dU) _
  have e₃ : diff J F q (P.L q θ') = diff J F q (P.L q θ) + diff J F q ((0:ℝ),Canonical.V P q θ θ') +
      (Canonical.q P q θ θ' : ℂ) * diff J F q ((0:ℝ),PhaseSlab.normal P q θ) := by
    conv_lhs => rw [(null_exchange P q θ θ').2]
    rw [map_add,map_add,map_smul,Complex.real_smul]
  have e₄ : diff J (fun p => -(oscillation P p θ θ' l l' * Canonical.flux₂ P p θ θ' l l' F G)) q
      (P.L q θ') = -(oscillation P q θ θ' l l' *
        diff J (fun p => Canonical.flux₂ P p θ θ' l l' F G) q (P.L q θ') +
          diff J (fun p => oscillation P p θ θ' l l') q (P.L q θ') *
            Canonical.flux₂ P q θ θ' l l' F G) := by
    rw [← deriv_product hq de dR]
    exact DFunLike.congr_fun ((point_differentiable hq hz).hasFDerivWithinAt.neg.fderivWithin
      (Buffer.side_unique J q hq)) _
  have e₅ : (Canonical.cPair P q θ θ' l l' : ℂ) *
      ((-(l * Canonical.a P q θ * Canonical.q P q θ θ') : ℝ) : ℂ) * Complex.I =
        -Canonical.cPlus P q θ θ' l' := by
    have h₁ : (Canonical.q P q θ θ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h₀ q hq.1)
    have h₂ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
    have h₃ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    rw [Canonical.cPlus,Canonical.cPair]
    push_cast
    field_simp
  have e₇ : firstTerm P q θ θ' l' F G 2 =
      Canonical.cPlus P q θ θ' l' * (F q * Canonical.pairD P q θ θ' G) := rfl
  obtain ⟨e₆,e₈⟩ := null_divergence_value P θ' hq.1
  rw [complexDivergence_smul hz.neg (P.smooth_L (mem_univ θ')) hq,e₆,e₈,e₄,e₁,e₂,
    (coefficient_derivs P (l := l) hq (h₀ q hq.1) _).2,e₃,bracket_deriv P hG hq,e₇,secondTerm_sum,
    secondCoefficient,Canonical.flux₂]
  push_cast at e₅ ⊢
  linear_combination (-(oscillation P q θ θ' l l' * (F q * Canonical.pairD P q θ θ' G))) * e₅

end Pointwise

end Curvature.Aggregation.OrientedGram
