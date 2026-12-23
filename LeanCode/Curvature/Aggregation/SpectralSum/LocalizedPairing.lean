import Curvature.Aggregation.SpectralSum.ComponentPairing
import Curvature.Aggregation.SpectralSum.LevelPairing
import Curvature.Aggregation.SpectralSum.PairingReduction

/-!
# Localized sum at frequencies at least one

Lemma `st:fd147-1:localized-pairing`. For each `C_TP ≥ 0` there is `C_loc ≥ 1`, chosen from the
fixed choices and `C_TP` alone, with `‖U_{p,r}h‖₀ ≤ C_loc e_p‖h‖` for every datum with `η ≤ η_sym`
and the signed test at `C_TP`, for `p ∈ ℕ₀`, `r ∈ {0,1}`, `1 ≤ A < ∞` and `h ∈ L²(dξ)` which
vanishes almost everywhere off `1 ≤ |ξ| ≤ A`. The bound of each of the four scalar components is the
sum of the three pairings with the tests `G_j`. The shell lemma gives the first two, the level
estimate at almost every fixed angle with the common coefficient `w = div_{g_t}(bqN)` gives the
third.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.PhaseSlab (size)
open Spectral hiding annulus
open SpectralSum

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

/-- The bound of one component, with one constant for the four multipliers. -/
theorem PhysicalData.component_pairing (C : PhysicalChoices p) {CTP : ℝ} (hT : 0 ≤ CTP) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ {S η : ℝ} (D : PhysicalData C S η), η ≤ C.tests.ηsym →
      D.SignedTest CTP → ∀ (o : Option (Fin 3)) (m : ℕ) (A : ℝ),
        ∀ g : Space → ℂ, Datum (band 1 A) g →
          eLpNorm (D.out (D.shellSymbol o m) g) 2 D.dV₀ ≤
            ENNReal.ofReal (Cc * D.e m) * eLpNorm g 2 volume := by
  obtain ⟨Ct,hCt,ht⟩ := PhysicalData.tensor_annuli C hT
  obtain ⟨Cl,hCl,hl⟩ := SignedPrefix.level_pairing C.toPrefixChoices
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  have hs := zero_le_one.trans C.one_le_shellConstant
  have hC := zero_le_one.trans hCt
  have hf := testConstant_nonneg
  refine ⟨(testConstant * Ct + Ct * (9 * C.K * C.K * √testConstant) +
    Cl * C.shellConstant * √(4 * Real.pi) * √testConstant) * C.K,by positivity,
      fun {S η} D hη T o m A g d => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt A (one_lt_two (α := ℝ))
  have hw : D.Own (D.shellDiv o m) (C.shellConstant * D.e m) := (D.shell_symbols hη o m).2.2.2.2
  refine (D.component_bound hCt o m (ht D hη T o m).2
    (hn.trans (pow_lt_pow_right₀ one_lt_two n.lt_succ_self)) d
    (mul_nonneg hCl hw.nonneg) (fun G hG θ q hq => hl D.toSignedPrefix hw θ n G q hG hq) hw.smooth
      ((D.shellSymbol_own hη o m).out_memLp one_pos d).2).trans_eq ?_
  congr 2
  ring

/-- **Lemma** `st:fd147-1:localized-pairing`. The operator `U_{p,r}` is `D.innerOp p r`, the norm
`‖·‖₀` is the norm of `L²(dV₀)` of the pointwise length, and `e_p` is `D.e p`. The constant is
chosen after the fixed choices and `C_TP`, before the slab, the datum, `p`, `r`, `A` and `h`. -/
theorem PhysicalData.localized_pairing (C : PhysicalChoices p) {CTP : ℝ} (hT : 0 ≤ CTP) :
    ∃ Cloc : ℝ, 1 ≤ Cloc ∧ ∀ {S η : ℝ} (D : PhysicalData C S η), η ≤ C.tests.ηsym →
      D.SignedTest CTP → ∀ m r : ℕ, r ≤ 1 → ∀ A : ℝ, 1 ≤ A → ∀ h : Space → ℂ,
        MemLp h 2 volume → (∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ A} → h ξ = 0) →
          eLpNorm (fun x => size D.datum.slab x (D.innerOp m r h x)) 2 D.dV₀ ≤
            ENNReal.ofReal (Cloc * D.e m) * eLpNorm h 2 volume := by
  obtain ⟨Cc,h1,h2⟩ := PhysicalData.component_pairing C hT
  refine ⟨max 1 (3 * Cc),le_max_left _ _,fun {S η} D hη T m r hr A _ h hh h0 => ?_⟩
  refine (D.pairing_components h1 hr (fun o g d => h2 D hη T o m A g d) hh h0).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (D.e_pos m).le)) le_rfl

end Curvature.Aggregation
