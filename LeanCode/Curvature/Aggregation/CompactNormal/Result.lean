import Curvature.Aggregation.CompactNormal.RoughRows

/-!
# The compact part of the first normal row

Lemma `st:fm144-3:compact-normal`. The identity of the second adjoint with `G = N'f'` is expanded
into nine bulk rows and the endpoint row at `t = S` and `t = 0`. In either order of the caps the
identity holds at every pair of frequencies, all integrals over the slab, the end slices and both
annular caps converge absolutely, and the sum of the moduli of the integrated rows is at most
`C E (Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹ + Λ⁻¹ + Λ^(-1/2) r⁻²)`. Hence the pairing of `iafN'f'/λ'` has the
same bound. The constant depends only on the bounds of the data and on `K_b`.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs
open Initial.Differentiate (unit)
open Optical
open Optical.NormalData (Event)
open OrientedGram (oscillation)
open PreparedPair (normalSymbol)

section Pair

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : NormalConstants} (P : NormalPair κ G)

/-- The sum of the moduli of the nine bulk rows and of the endpoint rows at `t = S` and `t = 0`,
after both spectral integrations. -/
def rowTotal : ℝ :=
  (∑ i, ‖P.pairing G.dV (bulkSymbol G.phase P.symbol.f P.symbol.f i)‖) +
    ‖P.pairing ((PhaseSlab.sliceVolume G.slab S).map (Prod.mk S))
      (endSymbol G.phase P.symbol.f P.symbol.f)‖ +
    ‖P.pairing ((PhaseSlab.sliceVolume G.slab 0).map (Prod.mk 0))
      (endSymbol G.phase P.symbol.f P.symbol.f)‖

/-- The integrated identity bounds the pairing by the sum of the moduli. -/
theorem pairing_rows :
    ‖P.pairing G.dV (normalSymbol G.phase P.symbol.f P.symbol.f)‖ ≤ rowTotal P := by
  have h := (pair_adjoint P.toGeometryPair).identity
  change P.pairing G.dV _ = (∑ i, P.pairing G.dV _) - (P.pairing _ _ - P.pairing _ _) at h
  rw [h,rowTotal,add_assoc]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sub_le _ _))

theorem bulk_index : ∀ i : Fin 9, i ∈ ({0,3} : Set (Fin 9)) ∨ ∃ j, mildIndex j = i := by
  intro i
  fin_cases i
  exacts [.inl (.inl rfl),.inr ⟨0,rfl⟩,.inr ⟨1,rfl⟩,.inl (.inr rfl),.inr ⟨2,rfl⟩,.inr ⟨3,rfl⟩,
    .inr ⟨4,rfl⟩,.inr ⟨5,rfl⟩,.inr ⟨6,rfl⟩]

/-- The identity of the second adjoint for one pair of frequencies on the two caps. -/
theorem pair_fixed {z : Space × Space} (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
    ∫ q, oscillation G.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        (normalSymbol G.phase P.symbol.f P.symbol.f q z -
          ∑ i, bulkSymbol G.phase P.symbol.f P.symbol.f i q z) ∂G.dV =
      -((∫ x, oscillation G.phase (S,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
          endSymbol G.phase P.symbol.f P.symbol.f (S,x) z ∂PhaseSlab.sliceVolume G.slab S) -
        ∫ x, oscillation G.phase (0,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
          endSymbol G.phase P.symbol.f P.symbol.f (0,x) z ∂PhaseSlab.sliceVolume G.slab 0) :=
  fixed_normal P.cap_weights P.ball_compact P.symbol.f_joint P.symbol.f_joint
    (fun q _ hq θ => P.scalar_off hq θ) (fun q hq w hw => by
      obtain ⟨h₁,h₂⟩ := P.mem_pairs.mp hw
      obtain ⟨g₁,g₂,g₃⟩ := P.cap_gap hq.1 h₁.2 h₂.2
      exact ⟨⟨hq.1,mem_univ _⟩,g₁.trans_le (g₂.trans g₃)⟩) (P.mem_pairs.mpr hz)

end Pair

/-- The compact part of the first normal row in either order of the caps. The constant is chosen
after the numerical bounds of the data and `K_b` only. -/
theorem compact_normal (κ : NormalConstants) (Kg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P₀ : NormalPair κ G),
    ∀ P ∈ ({P₀,P₀.swap} : Set (NormalPair κ G)),
      (∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1,
        ∫ q, oscillation G.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
            (normalSymbol G.phase P.symbol.f P.symbol.f q z -
              ∑ i, bulkSymbol G.phase P.symbol.f P.symbol.f i q z) ∂G.dV =
          -((∫ x, oscillation G.phase (S,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
              endSymbol G.phase P.symbol.f P.symbol.f (S,x) z ∂PhaseSlab.sliceVolume G.slab S) -
            ∫ x, oscillation G.phase (0,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
              endSymbol G.phase P.symbol.f P.symbol.f (0,x) z
                ∂PhaseSlab.sliceVolume G.slab 0)) ∧
      NormalAdjoint G.phase (P.η 0) (P.η 1) P.spectral.v P.symbol.f P.symbol.f ∧
      rowTotal P ≤ C * (P₀.E * normalCost P₀.toScalarPair) ∧
      ‖P.pairing G.dV (normalSymbol G.phase P.symbol.f P.symbol.f)‖ ≤
        C * (P₀.E * normalCost P₀.toScalarPair) := by
  obtain ⟨C₁,h₁,hm⟩ := mild_rows κ.toGeometryConstants Kg
  have h₂ := (roughConstant_parts κ Kg).1
  refine ⟨11 * (C₁ + roughConstant κ Kg),by positivity,fun {S G} P₀ P hP => ?_⟩
  have h₃ : rowTotal P ≤ 11 * (C₁ + roughConstant κ Kg) * (P.E * normalCost P.toScalarPair) := by
    set R := P.E * normalCost P.toScalarPair with hR
    have hR₀ : 0 ≤ R := mul_nonneg P.E_nonneg (cost_parts P.toScalarPair).1
    obtain ⟨r₁,r₂⟩ := rough_rows P
    have hb (x : ℝ) (hx : x ≤ roughConstant κ Kg * R) : x ≤ (C₁ + roughConstant κ Kg) * R :=
      hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) hR₀)
    have h₄ (i : Fin 9) : ‖P.pairing G.dV (bulkSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
        (C₁ + roughConstant κ Kg) * R := by
      rcases bulk_index i with hi | ⟨j,rfl⟩
      · exact hb _ (r₁ i hi)
      · exact (hm P.toGeometryPair j).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hR₀)
    have h₅ := Finset.sum_le_sum fun (i : Fin 9) (_ : i ∈ Finset.univ) => h₄ i
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₅
    have h₆ := hb _ (r₂ S (.inr rfl))
    have h₇ := hb _ (r₂ 0 (.inl rfl))
    rw [rowTotal]
    refine (add_le_add (add_le_add h₅ h₆) h₇).trans_eq ?_
    push_cast
    ring
  have h₄ : P.E * normalCost P.toScalarPair = P₀.E * normalCost P₀.toScalarPair := by
    rcases hP with rfl | h
    · rfl
    · rw [mem_singleton_iff.mp h]
      have h₅ : P₀.swap.E = P₀.E := by
        change P₀.symbol.e ^ 2 * (P₀.γ 1 * P₀.γ 0) = _
        rw [GeometryPair.E,mul_comm (P₀.γ 1)]
      have h₆ : P₀.swap.r = P₀.r := P₀.toScalarPair.swap_eq.2.1
      change P₀.swap.E * (P₀.spectral.Λ ^ (-1/12 : ℝ) * P₀.swap.r ^ (-2:ℤ) +
        P₀.spectral.Λ ^ (-1/2 : ℝ) * P₀.swap.r ^ (-1:ℤ) + P₀.spectral.Λ⁻¹ +
          P₀.spectral.Λ ^ (-1/2 : ℝ) * P₀.swap.r ^ (-2:ℤ)) = _
      rw [h₅,h₆,normalCost]
  rw [h₄] at h₃
  exact ⟨fun z hz => pair_fixed P hz,pair_adjoint P.toGeometryPair,h₃,(pairing_rows P).trans h₃⟩

end Curvature.Aggregation.CompactNormal
