import Curvature.Aggregation.CoefficientBounds.GeometryRows
import Curvature.Aggregation.CoefficientBounds.TensorRows
import Curvature.Aggregation.CommonKernel

/-!
# The canonical coefficient on the compact inputs

Proposition `st:a17-b2-geometry:coefficient`. By the compact spatial adjoint the symbol
`B = iaFff'/λ'` of a cap pair has the same pairing as the canonical coefficient, which is the sum of
the twelve rows with a derivative of a compact scalar, the five rows with a derivative of a
coefficient and the nine quadratic rows. Their bounds contain the powers `r⁻³`, `Λ^(-1/2) r⁻²`,
`Λ^(-1/6) r⁻²`, `Λ^(-2/3) r⁻¹` and `Λ⁻¹ r⁻¹`. Since `Λ ≥ 1`, all of them are at most the common
kernel `𝓡_j(r) = r⁻³ + Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹`. The opposite order is the pair with the caps
exchanged, which has the same `E` and `r`.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open GeometricRows
open OrientedGram (AbsoluteRow)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-! ### The powers of the frequency -/

section Kernel

variable {κ : PairConstants} (P : ScalarPair κ G)

/-- The three summands of the common kernel. -/
theorem ScalarPair.kernel_terms : 0 ≤ commonKernel P.spectral.j P.r ∧
    P.r ^ (-3:ℤ) ≤ commonKernel P.spectral.j P.r ∧
    (∀ a : ℝ, a ≤ -1/12 → P.spectral.Λ ^ a * P.r ^ (-2:ℤ) ≤ commonKernel P.spectral.j P.r) ∧
    ∀ a : ℝ, a ≤ -1/2 → P.spectral.Λ ^ a * P.r ^ (-1:ℤ) ≤ commonKernel P.spectral.j P.r := by
  have hΛ := ScalarPair.one_le_Λ P.spectral
  have hΛ₀ := ScalarPair.Λ_pos P.spectral
  have hr := zero_le_one.trans P.one_le_r
  have h₁ : 0 ≤ P.r ^ (-3:ℤ) := zpow_nonneg hr _
  have h₂ : 0 ≤ P.spectral.Λ ^ (-1/12 : ℝ) * P.r ^ (-2:ℤ) :=
    mul_nonneg (Real.rpow_nonneg hΛ₀.le _) (zpow_nonneg hr _)
  have h₃ : 0 ≤ P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ) :=
    mul_nonneg (Real.rpow_nonneg hΛ₀.le _) (zpow_nonneg hr _)
  have e : commonKernel P.spectral.j P.r = P.r ^ (-3:ℤ) +
      P.spectral.Λ ^ (-1/12 : ℝ) * P.r ^ (-2:ℤ) + P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ) := rfl
  rw [e]
  refine ⟨by linarith,by linarith,fun a ha => ?_,fun a ha => ?_⟩
  · have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ ha)
      (zpow_nonneg hr (-2))
    linarith
  · have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ ha)
      (zpow_nonneg hr (-1))
    linarith

/-- The powers in the bounds of the rows with a derivative of a compact scalar. -/
theorem ScalarPair.part_kernel (i : Fin 4) : P.partCost i ≤ 2 * commonKernel P.spectral.j P.r := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := P.kernel_terms
  fin_cases i
  · exact (add_le_add (h₂ (-1/2) (by norm_num)) h₁).trans_eq (two_mul _).symm
  · exact (add_le_add (h₂ (-1/2) (by norm_num)) h₁).trans_eq (two_mul _).symm
  · exact (h₂ (-1/6) (by norm_num)).trans (by linarith)
  · exact (h₃ (-2/3) (by norm_num)).trans (by linarith)

/-- The powers in the bounds of the rows with a derivative of a coefficient. -/
theorem ScalarPair.slope_kernel (i : Fin 5) : P.slopeCost i ≤ commonKernel P.spectral.j P.r := by
  obtain ⟨-,h₁,h₂,h₃⟩ := P.kernel_terms
  fin_cases i
  · exact h₂ (-1/2) (by norm_num)
  · exact h₁
  · exact h₁
  · exact h₂ (-1/2) (by norm_num)
  · exact h₃ (-1) (by norm_num)

end Kernel

/-! ### The coefficient -/

/-- The pairing of `iaFff'/λ'` in the given order of the caps. The constant is fixed before the slab
and the cap pair. -/
theorem ordered_coefficient (κ : GeometryConstants) (Kg Cl : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      (∀ m, G.own (P.B m) 2 (fun q θ => PrefixData.slopeScreen G.phase θ q) ≤
        ENNReal.ofReal (Cl * P.symbol.η)) →
      ‖P.pairing G.dV (inputSymbol G.phase P.symbol.f P.symbol.f)‖ ≤
        C * P.E * commonKernel P.spectral.j P.r := by
  obtain ⟨C₁,h₁,b₁⟩ := scalar_rows κ Kg
  obtain ⟨C₂,h₂,b₂⟩ := tensor_rows κ Cl
  obtain ⟨C₃,h₃,b₃⟩ := geometry_rows κ Kg [] fun t ht => absurd ht List.not_mem_nil
  refine ⟨24 * C₁ + 5 * C₂ + 9 * C₃,by positivity,fun {S G} P hP => ?_⟩
  obtain ⟨a,e,-⟩ := P.compact_adjoint
  have hE := P.E_nonneg
  obtain ⟨k₀,k₁,-⟩ := P.toScalarPair.kernel_terms
  let R := commonKernel P.spectral.j P.r
  have c₁ (i : Fin 4) (j : Fin 3) :
      ‖P.pairing G.dV (scalarSymbol G.phase P.symbol.f P.symbol.f i j)‖ ≤ C₁ * P.E * (2 * R) :=
    (b₁ P i j).trans (mul_le_mul_of_nonneg_left (P.toScalarPair.part_kernel i) (by positivity))
  have c₂ (i : Fin 5) :
      ‖P.pairing G.dV (slopeSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤ C₂ * P.E * R :=
    (b₂ P hP i).trans (mul_le_mul_of_nonneg_left (P.toScalarPair.slope_kernel i) (by positivity))
  have c₃ (i : Fin 9) :
      ‖P.pairing G.dV (quadraticSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤ C₃ * P.E * R :=
    ((b₃ P).1 i).trans (mul_le_mul_of_nonneg_left k₁ (by positivity))
  have e' : P.pairing G.dV (inputSymbol G.phase P.symbol.f P.symbol.f) =
      (∑ i, ∑ j, P.pairing G.dV (scalarSymbol G.phase P.symbol.f P.symbol.f i j)) +
        ∑ i, P.pairing G.dV (slopeSymbol G.phase P.symbol.f P.symbol.f i) +
          ∑ i, P.pairing G.dV (quadraticSymbol G.phase P.symbol.f P.symbol.f i) := e.trans a.rows
  rw [e']
  refine (norm_add₃_le).trans ?_
  have d₁ : ‖∑ i, ∑ j, P.pairing G.dV (scalarSymbol G.phase P.symbol.f P.symbol.f i j)‖ ≤
      ∑ _i : Fin 4, ∑ _j : Fin 3, C₁ * P.E * (2 * R) :=
    norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => c₁ i j
  have d₂ : ‖∑ i, P.pairing G.dV (slopeSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
      ∑ _i : Fin 5, C₂ * P.E * R := norm_sum_le_of_le _ fun i _ => c₂ i
  have d₃ : ‖∑ i, P.pairing G.dV (quadraticSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
      ∑ _i : Fin 9, C₃ * P.E * R := norm_sum_le_of_le _ fun i _ => c₃ i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at d₁ d₂ d₃
  refine (add_le_add (add_le_add d₁ d₂) d₃).trans_eq ?_
  push_cast
  ring

/-- **Proposition `st:a17-b2-geometry:coefficient`.** Let the own `L²` norm of `∇_P(d_P log b)` be
at most `Cl η` on both caps. In either order of the caps the integral of `iaFff'/λ'` against the
Gram weights converges absolutely, on the slab and on every slice, and the pairing has the modulus
at most `CE𝓡_j(r)`. The constant depends only on the constants of the datum and on `Cl`. The second
pairing is the one of the datum with the roles of the caps exchanged, which has the same `E`, `j`
and `r`. -/
theorem compact_coefficient (κ : GeometryConstants) (Kg Cl : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      (∀ m, G.own (P.B m) 2 (fun q θ => PrefixData.slopeScreen G.phase θ q) ≤
        ENNReal.ofReal (Cl * P.symbol.η)) →
      (AbsoluteRow G.phase (P.η 0) (P.η 1) P.spectral.v
          (inputSymbol G.phase P.symbol.f P.symbol.f) ∧
        ‖CapInputs.pairing G.phase (P.η 0) (P.η 1) P.spectral.v G.dV
            (inputSymbol G.phase P.symbol.f P.symbol.f)‖ ≤
          C * P.E * commonKernel P.spectral.j P.r) ∧
      (AbsoluteRow G.phase (P.η 1) (P.η 0) P.spectral.v
          (inputSymbol G.phase P.symbol.f P.symbol.f) ∧
        ‖CapInputs.pairing G.phase (P.η 1) (P.η 0) P.spectral.v G.dV
            (inputSymbol G.phase P.symbol.f P.symbol.f)‖ ≤
          C * P.E * commonKernel P.spectral.j P.r) := by
  obtain ⟨C,hC,h⟩ := ordered_coefficient κ Kg Cl
  refine ⟨C,hC,fun {S G} P hP => ⟨⟨P.compact_adjoint.1.input,h P hP⟩,
    P.swap.compact_adjoint.1.input,?_⟩⟩
  have h₁ := h P.swap fun m => hP m.rev
  have hr : P.swap.r = P.r := P.toScalarPair.swap_eq.2.1
  rw [P.swap_E,hr] at h₁
  exact h₁

end Curvature.Aggregation.CapInputs
