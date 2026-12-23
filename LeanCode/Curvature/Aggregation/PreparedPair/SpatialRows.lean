import Curvature.Aggregation.PreparedPair.SecondData
import Curvature.Aggregation.PreparedPair.SpatialSlots

/-!
# The combined spatial row

Lemma `st:fd137-2:spatial-rows`. For the scalars `F = f` and `G = f'` of a prepared pair the
integral `I[FM/(λλ')]` converges absolutely and is at most `K E η (r⁻³ + Λ^(-1/6) r⁻²)`. The symbol
is the sum of the eleven contractions of Lemma `st:fd137-2:spatial-monomials` on the closed caps,
where the normals are different. The terms of the first two rows of the table cost
`Λ⁻² θ⁻³ Λ^(1/2) = r⁻³`, and the terms of the last three rows cost
`Λ⁻² θ⁻² Λ^(5/6) = Λ^(-1/6) r⁻²`.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Angular (Space Sphere)
open CapInputs
open GeometricRows (rowSymbol)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### Finite sums of symbols -/

section Sums

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)

/-- The pairing of a finite linear combination of symbols. -/
theorem combination_bound {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {B : ι → Event → Space × Space → ℂ} {b : ι → ℝ}
    (h : ∀ t ∈ s, Integrable (fun p : Event × (Space × Space) =>
        pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * B t p.1 p.2) (G.dV.prod volume) ∧
      ‖P.pairing G.dV (B t)‖ ≤ b t) :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      ∑ t ∈ s, c t * B t p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV fun q z => ∑ t ∈ s, c t * B t q z‖ ≤ ∑ t ∈ s, ‖c t‖ * b t := by
  classical
  haveI := G.physical_measures.1
  induction s using Finset.induction_on with
  | empty =>
    have h₁ : P.pairing G.dV (fun q z => ∑ t ∈ (∅ : Finset ι), c t * B t q z) = 0 := by
      have h₂ := pairing_smul (P := G.phase) (η := P.η 0) (η' := P.η 1) (v := P.spectral.v)
        (μ := G.dV) (B := fun _ _ => 0) 0
      refine Eq.trans (congrArg (P.pairing G.dV) (funext fun q => funext fun z => ?_))
        (h₂.trans (zero_mul _))
      rw [Finset.sum_empty,mul_zero]
    refine ⟨?_,by rw [h₁,norm_zero,Finset.sum_empty]⟩
    simp only [Finset.sum_empty,mul_zero]
    exact integrable_zero _ _ _
  | insert t s ht ih =>
    have h₁ := h t (Finset.mem_insert_self t s)
    have h₂ := ih fun u hu => h u (Finset.mem_insert_of_mem hu)
    have h₃ : Integrable (fun p : Event × (Space × Space) =>
        pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * (c t * B t p.1 p.2)) (G.dV.prod volume) :=
      (h₁.1.const_mul (c t)).congr (.of_forall fun p => mul_left_comm _ _ _)
    have h₄ : P.pairing G.dV (fun q z => ∑ u ∈ insert t s, c u * B u q z) =
        c t * P.pairing G.dV (B t) + P.pairing G.dV fun q z => ∑ u ∈ s, c u * B u q z := by
      refine Eq.trans (congrArg (P.pairing G.dV) (funext fun q => funext fun z =>
        Finset.sum_insert ht)) ((pairing_add G.dV_mem h₃ h₂.1).trans ?_)
      exact congrArg (· + _) (pairing_smul (P := G.phase) (B := B t) (c t))
    constructor
    · refine (h₃.add h₂.1).congr (.of_forall fun p => ?_)
      exact (mul_add _ _ _).symm.trans (congrArg _
        (Finset.sum_insert (f := fun u => c u * B u p.1 p.2) ht).symm)
    · rw [h₄,Finset.sum_insert ht]
      refine (norm_add_le _ _).trans (add_le_add ?_ h₂.2)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h₁.2 (norm_nonneg _)

end Sums

/-! ### The row on two caps -/

/-- The product `f M` for two angles, where `M` is formed with `f'` at the second angle. -/
def spatialRow {S Kg : ℝ} {G : ChartedSlab S Kg} (F : SymbolData G) (q : Event) (θ θ' : Sphere) :
    ℝ := F.f q θ * Canonical.spatialM G.phase (fun p => F.f p θ') q θ θ'

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)

/-- On the product of the closed caps the normals are different. -/
theorem cap_normals {q : Event} (hq : q.1 ∈ Icc 0 S) {θ θ' : Sphere} (hθ : θ ∈ P.B 0)
    (hθ' : θ' ∈ P.B 1) : PhaseSlab.normal G.phase q θ ≠ PhaseSlab.normal G.phase q θ' := by
  intro hN
  have h₁ := P.cap_gap hq hθ hθ'
  have h₂ : Canonical.q G.phase q θ θ' = 0 := by
    change G.slab.slice q (PhaseSlab.normal G.phase q θ) (PhaseSlab.normal G.phase q θ') - 1 = 0
    rw [← hN,PhaseSlab.normal_unit G.phase hq (mem_univ θ),sub_self]
  rw [h₂,abs_zero] at h₁
  exact lt_irrefl _ (h₁.1.trans_le h₁.2.1)

/-- On the closed slab and the product of the closed caps the symbol is the combination of the
eleven contractions. -/
theorem row_symbols (e : SliceFrame G.slab) {q : Event} (hq : q.1 ∈ Icc 0 S) {z : Space × Space}
    (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
    ∑ t : SpatialTerm, (t.coeff : ℂ) * t.pairSymbol e P.symbol q z =
      rowSymbol (spatialRow P.symbol) q z := by
  have h := angle_expansion e hq (P.symbol.f q (unit z.1)) (fun p => P.symbol.f p (unit z.2))
    (cap_normals P hq hz.1.2 hz.2.2) (x := P.symbol.scalarArray e .f q (unit z.1))
    (y := P.symbol.scalarArray e .dP q (unit z.2)) (fun _ => rfl)
    fun J => (G.raised_entries e P.symbol hq (unit z.2) J).2.1
  have h₁ : rowSymbol (spatialRow P.symbol) q z = ((‖z.1‖ ^ (-1:ℤ) * ‖z.2‖ ^ (-1:ℤ) : ℝ) : ℂ) *
      (spatialRow P.symbol q (unit z.1) (unit z.2) : ℂ) := by
    rw [rowSymbol,← Complex.ofReal_mul,zpow_neg_one,zpow_neg_one,← mul_inv,div_eq_inv_mul]
  rw [h₁,spatialRow,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- The cost of a term. The two first rows of the table give `r⁻³`, the three others give
`Λ^(-1/6) r⁻²`. -/
theorem term_cost (t : SpatialTerm) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ t.monomial.power * P.spectral.Λ ^ t.exponent ≤
      P.r ^ (-3:ℤ) + P.spectral.Λ ^ (-1/6 : ℝ) * P.r ^ (-2:ℤ) := by
  have hΛ := ScalarPair.Λ_pos P.spectral
  have hr := zero_lt_one.trans_le P.one_le_r
  have h₁ : 0 ≤ P.spectral.Λ ^ (-1/6 : ℝ) * P.r ^ (-2:ℤ) := by positivity
  have h₂ : 0 ≤ P.r ^ (-3:ℤ) := by positivity
  have h₃ : P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * P.spectral.Λ ^ (1/2:ℝ) = P.r ^ (-3:ℤ) := by
    rw [P.degree_cost 3 (1/2),show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,
      Real.rpow_zero,one_mul]
  have h₄ : P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * P.spectral.Λ ^ (5/6:ℝ) =
      P.spectral.Λ ^ (-1/6 : ℝ) * P.r ^ (-2:ℤ) := by
    rw [P.degree_cost 2 (5/6),show (5/6 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = -1/6 by norm_num]
  cases t with
  | tau' | d | d' | chi | chi' | chiVV => exact h₃.trans_le (le_add_of_nonneg_right h₁)
  | zetaV | zeta | kD | kN' | lapse => exact h₄.trans_le (le_add_of_nonneg_left h₂)

/-- The row on two caps. The constant is fixed before the slab and the cap pair. -/
theorem spatial_pairing (κ : GeometryConstants) (Kg : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
        rowSymbol (spatialRow P.symbol) p.1 p.2) (G.dV.prod volume) ∧
      ‖P.pairing G.dV (rowSymbol (spatialRow P.symbol))‖ ≤ K * (P.E * P.symbol.η) *
        (P.r ^ (-3:ℤ) + P.spectral.Λ ^ (-1/6 : ℝ) * P.r ^ (-2:ℤ)) := by
  refine ⟨∑ t : SpatialTerm, ‖(t.coeff : ℂ)‖ * t.rowConstant κ Kg,Finset.sum_nonneg fun t _ =>
    mul_nonneg (norm_nonneg _) (t.rowConstant_nonneg κ Kg),fun {S G} P => ?_⟩
  have hη := P.symbol.η_mem.1.le
  have hE := P.E_nonneg
  have h := combination_bound P Finset.univ (fun t : SpatialTerm => (t.coeff : ℂ))
    fun t _ => t.pairing_bound P P.frame
  have hs := GeometryPair.symbol_congr (P := P)
    (fun q hq z hz => row_symbols P P.frame hq hz) h.1
  refine ⟨hs.1,(congrArg norm hs.2).trans_le (h.2.trans ?_)⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_assoc (‖(t.coeff : ℂ)‖),mul_assoc (‖(t.coeff : ℂ)‖)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (term_cost P t)
    (mul_nonneg (t.rowConstant_nonneg κ Kg) (mul_nonneg hE hη))) (norm_nonneg _)

end Curvature.Aggregation.PreparedPair

/-! ### The row of a prepared pair -/

namespace Curvature.Aggregation.PairDatum

open Angular (Space)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open PreparedPair (spatial_pairing)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- The multiplier `FM/(λλ')` with `F = f` at the first direction, `G = f'` at the second one and
the scalar `M` of Lemma `st:fd137-2:spatial-monomials`. -/
def spatialMultiplier (d : PairDatum C κ) (q : Event) (z : Space × Space) : ℂ :=
  ((d.f q (unit z.1) * Canonical.spatialM d.phase (fun p => d.f p (unit z.2)) q (unit z.1)
    (unit z.2) / (‖z.1‖ * ‖z.2‖) : ℝ) : ℂ)

/-- **Lemma `st:fd137-2:spatial-rows`.** There is a constant, chosen after the parameters of the
datum and before the datum, such that for every datum the integral `I[FM/(λλ')]` converges
absolutely and is at most `K E η (r⁻³ + Λ^(-1/6) r⁻²)`. -/
theorem spatial_rows (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ d : PairDatum C κ, d.Admissible d.X.dV d.spatialMultiplier ∧
      ‖d.I d.spatialMultiplier‖ ≤ K * d.E * d.η *
        (d.r ^ (-3:ℤ) + d.Λ ^ (-1/6 : ℝ) * d.r ^ (-2:ℤ)) := by
  obtain ⟨K,hK,h⟩ := spatial_pairing κ.toNormalConstants.toGeometryConstants C.K
  refine ⟨K,hK,fun d => ?_⟩
  have h₁ := h d.record.toGeometryPair
  have hE : d.record.E = d.E := d.record_eq.2.2.2.2.2.2.1
  haveI := d.physical.1.1
  constructor
  · exact d.admissible_iff.mpr (CapInputs.pairing_prod (P := d.phase) d.physical.1.2 h₁.1).1
  · have h₂ := h₁.2
    rw [hE,← mul_assoc] at h₂
    exact h₂

end Curvature.Aggregation.PairDatum
