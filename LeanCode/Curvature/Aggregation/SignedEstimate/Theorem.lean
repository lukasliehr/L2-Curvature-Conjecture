import Curvature.Aggregation.OrientedComparison.Comparison
import Curvature.Aggregation.SignedEstimate.CrossBounds
import Curvature.Aggregation.SpectralSum.SignedTest

/-!
# The uniform signed estimate on every prepared prefix

Theorem `st:p1-signed:theorem`. After the choices one constant `C_TP ≥ 0` bounds the sum of
`2 Re ⟨V_ν,V_ν'⟩` over the unordered separated pairs of `Γ(Ω)` by `C_TP η²κ^{2p}‖h₀‖²` with
`κ = 1/64`, for every prepared prefix with either sign and either branch, all `p,j ≥ 0`, every cell
`Ω`, every class `h₀` supported in the annular sector and every Borel representative which vanishes
off it. With `C_P = C_sec` it is `C_TP = 56π²C_P² + C_RK (K_F/2+2K_S+4K_G)`. On the prefix of a
physical datum this is the test of `st:fd147-1:signed-test`.
-/

open MeasureTheory Set
open scoped ComplexConjugate ENNReal Real
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (Event Sign)
open PrefixData (slots)
open Spectral (Datum Represents classes)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The signed sum of a prefix -/

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- `⟨v,w⟩ = ∫ v conj w dV` with `dV = n dt dμ_t`, linear in the first slot. -/
def bulkInner (v w : Event → ℂ) : ℂ := ∫ q, v q * conj (w q) ∂X.dV

theorem bulkInner_symm (v w : Event → ℂ) :
    2 * (X.bulkInner v w).re = 2 * (X.bulkInner w v).re := by
  have h : X.bulkInner w v = conj (X.bulkInner v w) := by
    rw [bulkInner,bulkInner,← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul,Complex.conj_conj,mul_comm]
  rw [h,Complex.conj_re]

/-- The number `2 Re ⟨V_ν,V_ν'⟩` of the unordered pair `{ν,ν'}`. -/
def capPair (j r : ℕ) (h : Space → ℂ) : Sym2 Sphere → ℝ :=
  Sym2.lift ⟨fun ν ν' => 2 * (X.bulkInner (X.V j r h ν) (X.V j r h ν')).re,
    fun _ _ => X.bulkInner_symm _ _⟩

theorem capPair_mk (j r : ℕ) (h : Space → ℂ) (ν ν' : Sphere) : X.capPair j r h s(ν,ν') =
    2 * (∫ q, X.V j r h ν q * conj (X.V j r h ν' q) ∂X.dV).re := rfl

/-- The signed estimate with the constant `C_TP` on one prefix. For all `p = r` and `j`, every cell
`Ω_k`, every class `h₀ ∈ L²(dξ;ℂ)` which vanishes almost everywhere off
`{Λ/2 ≤ |ξ| ≤ 2Λ, ξ/|ξ| ∈ Ω_k}`, `Λ = 2^j`, and every finite Borel representative `h` which is zero
off this set, the cap fields belong to `L²(dV)` and the sum of `2 Re ⟨V_ν,V_ν'⟩` over the unordered
pairs of centres in `Γ(Ω_k)` with `√Λ|ν-ν'| ≥ r_*` is at most `C_TP η²κ^{2r}‖h₀‖²`, `κ = 1/64`. -/
def SignedBound (CTP : ℝ) : Prop :=
  ∀ (r j : ℕ) (k : Fin C.caps.K₀) (h₀ : classes ((X.system j).cell ((X.system j).Ω k)))
    (h : Space → ℂ), Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val h →
      (∀ ν ∈ (X.system j).Γ, MemLp (X.V j r h ν) 2 X.dV) ∧
        ∑ P ∈ (X.system j).separatedPairs ((X.system j).Ω k), X.capPair j r h P ≤
          CTP * (η ^ 2 * (1/64) ^ (2*r) * ‖h₀.val‖ ^ 2)

end SignedPrefix

/-! ### The estimate for one test -/

namespace SignedTest

variable {C : PrefixChoices p} {κ : ProductConstants} (t : SignedTest C κ)

/-- The datum of the signed angular form with the prefix, the phase and `p,j,Ω,h` of the test. -/
def cross (h : t.X.NormalDifferential) : CrossData C where
  S := t.S
  η := t.η
  X := t.X
  choice := t.choice
  differential := h

/-- `∑_o Re X_o ≤ 56π²C_P²ℰ` with `C_P = C_sec`. -/
theorem cross_sum (h : t.X.NormalDifferential) :
    ∑ o ∈ t.orders, (t.crossRow o).re ≤ 56 * π ^ 2 * κ.Csec ^ 2 * t.energy := by
  have h₁ : (t.cross h).GradientBound κ.Csec := fun v θ => t.field.screen_faces t.r v θ
  have h₂ := ((t.cross h).cross_form.2 κ.Csec (zero_lt_one.trans_le κ.one_le_Csec) h₁).2
  have h₃ : (t.cross h).energy = t.energy := by
    rw [CrossData.energy_eq]
    change t.e ^ 2 * (eLpNorm t.h 2 volume).toReal ^ 2 = t.e ^ 2 * ‖t.h₀.val‖ ^ 2
    rw [t.represents.norm,toReal_enorm]
  rw [h₃] at h₂
  exact h₂

/-- The signed sum of a test, with `C_TP = 56π²C_P² + C_RK K'`. -/
theorem signed_sum (h : t.X.NormalDifferential) {K : ℝ} (hK : 0 ≤ K)
    (H : ∑ P ∈ t.pairs, t.capPair P ≤
      ∑ o ∈ t.orders, (t.crossRow o).re + K * ∑ o ∈ t.orders, t.W o) :
    ∑ P ∈ t.pairs, t.capPair P ≤
      (56 * π ^ 2 * κ.Csec ^ 2 + kernelConstant C.caps.c₀ C.caps.c * K) * t.energy :=
  calc ∑ P ∈ t.pairs, t.capPair P
      ≤ ∑ o ∈ t.orders, (t.crossRow o).re + K * ∑ o ∈ t.orders, t.W o := H
    _ ≤ 56 * π ^ 2 * κ.Csec ^ 2 * t.energy +
        K * (kernelConstant C.caps.c₀ C.caps.c * t.energy) :=
      add_le_add (t.cross_sum h) (mul_le_mul_of_nonneg_left t.masses.2.2.2 hK)
    _ = _ := by ring

end SignedTest

/-! ### Prepared prefixes -/

/-- The signed test of a prepared prefix for `p = r`, `j`, a cell, a class and a representative. The
split and the interval of labels are those of the prepared data. -/
def PreparedData.test {C : PreparedChoices p} {S η : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (d : PreparedData C X) (r j : ℕ) (k : Fin C.caps.K₀)
    (h₀ : classes ((X.system j).cell ((X.system j).Ω k))) (h : Space → ℂ)
    (H : Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val h) :
    SignedTest C.toPrefixChoices C.products where
  S := S
  η := η
  X := X
  Xo q θ := slots (d.sectors.inner q θ)
  Yo q θ := slots (d.sectors.rest q θ)
  lo := d.lo
  hi := d.hi
  field := d.products
  r := r
  j := j
  k := k
  h₀ := h₀
  h := h
  represents := H

/-- **Theorem** `st:p1-signed:theorem`. There is `C_TP ≥ 0`, depending only on the choices `C`, such
that every prepared signed prefix of any length `S` and size `η`, with either extension sign and
either increasing branch, satisfies the signed estimate `SignedBound C_TP`, that is
`∑_{ {ν,ν'} ∈ 𝒫 } 2 Re ⟨V_ν,V_ν'⟩ ≤ C_TP η²κ^{2p}‖h₀‖²` for all `p,j ≥ 0`, all cells `Ω`, all
classes `h₀` on the annular sector of `Ω` and all their Borel representatives which vanish off it.
The same constant holds on the domain of any one signed datum. -/
theorem signed_estimate (C : PreparedChoices p) : ∃ CTP : ℝ, 0 ≤ CTP ∧
    (∀ {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η), IsPrepared C X → X.SignedBound CTP) ∧
    ∀ (I : CutoffInput p) (q : Sign), ∀ x ∈ datumDomain C I q, x.X.SignedBound CTP := by
  obtain ⟨K_F,K_S,K_G,hF,hS,hG,H⟩ := summed_comparison C.toPrefixChoices C.products
  have hK : 0 ≤ K_F / 2 + 2 * K_S + 4 * K_G := by positivity
  have key {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η) (hX : IsPrepared C X) :
      X.SignedBound (56 * π ^ 2 * C.products.Csec ^ 2 +
        kernelConstant C.caps.c₀ C.caps.c * (K_F / 2 + 2 * K_S + 4 * K_G)) := by
    obtain ⟨d⟩ := hX
    intro r j k h₀ h hh
    have h₁ := H (d.test r j k h₀ h hh)
    have h₂ : (d.test r j k h₀ h hh).energy = η ^ 2 * (1/64) ^ (2*r) * ‖h₀.val‖ ^ 2 := by
      change (η * (1/64) ^ r) ^ 2 * ‖h₀.val‖ ^ 2 = _
      rw [mul_pow,← pow_mul,mul_comm r 2]
    exact ⟨h₁.1,h₂ ▸ (d.test r j k h₀ h hh).signed_sum d.normalDifferential hK h₁.2⟩
  exact ⟨_,add_nonneg (by positivity) (mul_nonneg (kernelConstant_nonneg _ _) hK),key,
    fun I q x hx => key x.X hx.1⟩

/-! ### The test of the physical error -/

/-- The bound for a function `h` as spectral datum, with its own `L²` norm. -/
theorem SignedPrefix.SignedBound.of_datum {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {CTP : ℝ} (H : X.SignedBound CTP) {r j : ℕ} {k : Fin C.caps.K₀} {h : Space → ℂ}
    (d : Datum ((X.system j).cell ((X.system j).Ω k)) h) :
    (∀ ν ∈ (X.system j).Γ, MemLp (X.V j r h ν) 2 X.dV) ∧
      ∑ P ∈ (X.system j).separatedPairs ((X.system j).Ω k), X.capPair j r h P ≤
        CTP * X.e r ^ 2 * (eLpNorm h 2 volume).toReal ^ 2 := by
  obtain ⟨h₁,h₂⟩ := d.represents
  obtain ⟨h₃,h₄⟩ := H r j k ⟨_,h₁⟩ h h₂
  refine ⟨h₃,h₄.trans_eq ?_⟩
  rw [h₂.norm,toReal_enorm,SignedPrefix.e,mul_pow,← pow_mul,mul_comm r 2,mul_assoc CTP]

/-- On the prefix of a physical datum the signed estimate is the test `st:fd147-1:signed-test`. -/
theorem SignedPrefix.SignedBound.physical {C : PhysicalChoices p} {S η : ℝ} {D : PhysicalData C S η}
    {CTP : ℝ} (h₀ : 0 ≤ CTP) (H : D.toSignedPrefix.SignedBound CTP) : D.SignedTest CTP where
  nonneg := h₀
  memLp _ j _ _ d ν hν := (H.of_datum d).1 ν ((D.system j).mem_centres.mp hν).1
  pairs _ _ _ _ d := (H.of_datum d).2

end Curvature.Aggregation
