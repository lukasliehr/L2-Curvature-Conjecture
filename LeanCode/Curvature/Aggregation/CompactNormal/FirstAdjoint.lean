import Curvature.Aggregation.CompactNormal.DirectedRows

/-!
# The first adjoint on the full compact inputs

Proposition `st:p1-first:full`. The two ordered identities of the compact remainder are added. By
conjugate symmetry the Gram pairings give `2 Re ⟨V_ν,V_ν'⟩`, and
`2 Re ⟨V_ν,V_ν'⟩ - 𝔖I[c₊f U(f')] = 𝔖A_tr + 𝔖C₂ + 𝔖D₁ - 𝔖B_S + 𝔖B₀`. The paired bulk row and the two
paired time faces are bounded by the compact divergence estimate, the coefficient and normal rows by
the directed estimates. Since `Λ ≥ 1` and `r ≤ 2√Λ`, all bounds are multiples of
`E 𝓡_j(r)` with `𝓡_j(r) = r⁻³ + Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space)
open Initial.Differentiate (unit)
open Optical
open Optical.NormalData (Event)
open PreparedPair (seedSymbol)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### The kernels -/

/-- The three kernels of the rows are at most a multiple of the common kernel. -/
theorem kernels_le :
    d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) ≤ commonKernel d.pair.j d.r ∧
    d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ) ≤ commonKernel d.pair.j d.r ∧
    d.normalKernel ≤ 3 * commonKernel d.pair.j d.r ∧ 0 ≤ commonKernel d.pair.j d.r := by
  obtain ⟨hΛ₀,hr₀,-⟩ := d.sizes
  have hΛ : 1 ≤ d.Λ := one_le_pow₀ one_le_two
  have e : commonKernel d.pair.j d.r = d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) +
      d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ) := rfl
  have h₁ : 0 ≤ d.r ^ (-3:ℤ) := zpow_nonneg hr₀.le _
  have h₂ : 0 ≤ d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) := by positivity
  have h₃ : 0 ≤ d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ) := by positivity
  have h₄ : d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ) ≤ d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num))
      (zpow_nonneg hr₀.le _)
  have h₅ : d.Λ⁻¹ ≤ 2 * (d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ)) := by
    have hx : 0 < √d.Λ := Real.sqrt_pos.mpr hΛ₀
    have hg : d.gap ≤ 2 := d.record_eq.2.2.2.1 ▸ d.record.gap_le
    have h₆ : d.r ≤ √d.Λ * 2 := mul_le_mul_of_nonneg_left hg hx.le
    have h₇ : d.Λ ^ (-1/2 : ℝ) = (√d.Λ)⁻¹ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hΛ₀.le]
      norm_num
    have h₈ : d.Λ⁻¹ = (√d.Λ)⁻¹ * (√d.Λ)⁻¹ := by
      rw [← mul_inv,Real.mul_self_sqrt hΛ₀.le]
    have h₉ : (√d.Λ * 2)⁻¹ ≤ d.r⁻¹ := inv_anti₀ hr₀ h₆
    rw [h₇,h₈,zpow_neg_one]
    calc (√d.Λ)⁻¹ * (√d.Λ)⁻¹ = 2 * ((√d.Λ)⁻¹ * (√d.Λ * 2)⁻¹) := by
          rw [mul_inv]
          ring
      _ ≤ 2 * ((√d.Λ)⁻¹ * d.r⁻¹) := by gcongr
  rw [e,normalKernel]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-! ### The sum of the two orders -/

/-- The ordered pairing of the cap fields, `⟨V_ν,V_ν'⟩ = ∫ V_ν conj V_ν' dV`. -/
def gram : ℂ := ∫ q, d.capField 0 q * conj (d.capField 1 q) ∂d.X.dV

theorem gram_swap : d.swap.gram = conj d.gram := by
  rw [gram,gram,← integral_conj]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change d.capField 1 q * conj (d.capField 0 q) = conj (d.capField 0 q * conj (d.capField 1 q))
  rw [map_mul,Complex.conj_conj,mul_comm]

/-- The sum of the ordered identities,
`2 Re ⟨V_ν,V_ν'⟩ - 𝔖I[c₊f U(f')] = 𝔖A_tr + 𝔖C₂ + 𝔖D₁ - 𝔖B_S + 𝔖B₀`. -/
theorem gram_sum : 2 * d.gram.re - d.sym (fun d => d.I (seedSymbol d.phase d.f d.f)) =
    d.sym (fun d => d.Atr) + d.sym (fun d => d.C₂ d.f d.f) + d.sym (fun d => d.D₁ d.f d.f) -
      d.sym (fun d => d.Bt d.f d.f d.S) + d.sym (fun d => d.Bt d.f d.f 0) := by
  have h₁ := congrArg Complex.re d.compact_remainder.1.identity
  have h₂ := congrArg Complex.re d.compact_remainder.2.identity
  change (d.gram - _).re = _ at h₁
  change (d.swap.gram - _).re = _ at h₂
  rw [d.gram_swap,Complex.sub_re,Complex.conj_re] at h₂
  rw [Complex.sub_re] at h₁
  simp only [Complex.add_re,Complex.sub_re] at h₁ h₂
  simp only [sym]
  linarith

end PairDatum

/-- The conclusion of Proposition `st:p1-first:full` for the constant `K`. -/
structure FirstAdjoint (K : ℝ) (d : PairDatum C κ) : Prop where
  /-- The fields `V_σ(t,x) = ∫ e^{iλu_ω} (af)_ω η_σ(ω) h₀(ξ) dξ` belong to `L²(dV;ℂ)`. -/
  fields : ∀ m, MemLp (d.capField m) 2 d.X.dV ∧ ∀ q, d.capField m q =
    ∫ ξ, Complex.exp (Complex.I * ((‖ξ‖ * d.phase.phase (unit ξ) q : ℝ) : ℂ)) *
      (((Canonical.a d.phase q (unit ξ) * d.f q (unit ξ) : ℝ) : ℂ) *
        ((d.weight m (unit ξ) : ℂ) * d.pair.h ξ))
  /-- The pairings exist absolutely, the Gram pairing over the slab and the seeds in both orders
  over the product with the two annular caps. -/
  gram_integrable : Integrable (fun q => d.capField 0 q * conj (d.capField 1 q)) d.X.dV
  seeds : ∀ d' ∈ ({d,d.swap} : Set (PairDatum C κ)),
    d'.ConvergentRow (seedSymbol d'.phase d'.f d'.f)
  /-- The complex pairing is linear in its first slot. -/
  linear : ∀ (z : ℂ) (v v' w : Event → ℂ), MemLp v 2 d.X.dV → MemLp v' 2 d.X.dV →
    MemLp w 2 d.X.dV → ∫ q, (z * v q + v' q) * conj (w q) ∂d.X.dV =
      z * ∫ q, v q * conj (w q) ∂d.X.dV + ∫ q, v' q * conj (w q) ∂d.X.dV
  /-- `|2 Re ⟨V_ν,V_ν'⟩ - 𝔖I[c₊f U(f')]| ≤ K E 𝓡_j(r)`. -/
  bound : |2 * (∫ q, d.capField 0 q * conj (d.capField 1 q) ∂d.X.dV).re -
    d.sym (fun d => d.I (seedSymbol d.phase d.f d.f))| ≤ K * d.E * commonKernel d.pair.j d.r

/-- The first adjoint from the bounds of the paired bulk row and of the two paired time faces. The
constant depends only on the one in these bounds, the choices of the prefix and the numerical
bounds. -/
theorem first_adjoint_of (C : PrefixChoices p) (κ : ProductConstants) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (h : ∀ d : PairDatum C κ, |d.sym fun d => d.Atr| ≤
        K₁ * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ)) ∧
      ∀ t ∈ ({0,d.S} : Set ℝ), |d.sym fun d => d.Bt d.f d.f t| ≤
        K₁ * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ d : PairDatum C κ, FirstAdjoint K d := by
  obtain ⟨K₂,hK₂,h₂⟩ := directed_compact C κ
  refine ⟨1 + 3 * K₁ + 8 * K₂,by linarith,fun d => ?_⟩
  have hR := d.compact_remainder
  refine ⟨fun m => ⟨hR.1.fields m,fun q => ?_⟩,(hR.1.fields 0).integrable_mul (q := 2)
    (hR.1.fields 1).star,?_,hR.1.linear,?_⟩
  · rw [d.capField_eq,OrientedGram.nullField_apply]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
    rw [d.annular_datum.off ξ hξ,mul_zero,mul_zero,mul_zero]
  · rintro d' (rfl | hd)
    · exact hR.1.convergent.2.1
    · obtain rfl := mem_singleton_iff.mp hd
      exact hR.2.convergent.2.1
  · change |2 * d.gram.re - _| ≤ _
    rw [d.gram_sum]
    obtain ⟨k₁,k₂,k₃,k₄⟩ := d.kernels_le
    have hE := d.sizes.2.2.2.2
    have hE₁ : 0 ≤ K₁ * d.E := mul_nonneg hK₁ hE
    have hE₂ : 0 ≤ K₂ * d.E := mul_nonneg hK₂ hE
    have b₁ := (h d).1.trans (mul_le_mul_of_nonneg_left k₁ hE₁)
    have b₂ : |d.sym fun d => d.Bt d.f d.f d.S| ≤ _ :=
      ((h d).2 d.S (.inr rfl)).trans (mul_le_mul_of_nonneg_left k₂ hE₁)
    have b₃ := ((h d).2 0 (.inl rfl)).trans (mul_le_mul_of_nonneg_left k₂ hE₁)
    obtain ⟨-,-,a₁,a₂⟩ := h₂ d d (.inl rfl)
    obtain ⟨-,-,a₃,a₄⟩ := h₂ d d.swap (.inr rfl)
    have b₄ := (d.sym_le fun d => d.C₂ d.f d.f).trans (add_le_add a₁ a₃)
    have b₅ := (d.sym_le fun d => d.D₁ d.f d.f).trans (add_le_add a₂ a₄)
    have b₆ := mul_le_mul_of_nonneg_left k₃ hE₂
    have b₇ : 0 ≤ d.E * commonKernel d.pair.j d.r := mul_nonneg hE k₄
    rw [abs_le] at b₁ b₂ b₃ b₄ b₅ ⊢
    constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2,b₄.1,b₄.2,b₅.1,b₅.2]

end Curvature.Aggregation
