import Curvature.Strategy.Bootstrap.Potential

/-!
# The bootstrap quantities

The quantities `Φ₁,…,Φ₁₃` and `Φ₈',Φ₁₃'` of `st:strategyoftheproof:bootstrap` on a framed slab at
its final time, and their bounds. The test norms on null faces and the regions depend on the
convention and enter through the record `Tests`. The scalar quantities are infima of finite
admissible constants, with the value `+∞` if there are none. A finite infimum is admissible.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

local notation "A₄" => 𝓡∂ 4

universe u

/-- The norms and regions that depend on the choice of null faces: the supremum of the curvature
flux, the supremum of the angular norms, the slice energy and the regions of integration. The last
field is the requirement that the faces under consideration bound a region. -/
structure Tests (S : Slab.{u}) where
  flux : ℝ≥0∞
  angular : (S.M → ℝ) → ℝ≥0∞
  energy : (S.M → ℝ) → ℝ≥0∞
  regions : Set (Set S.M)
  covered : Prop

namespace Slab

variable (S : Slab.{u})

/-- The least constant in the scalar estimate `‖A_j ∂^j φ‖ ≤ c N(φ)`, over all smooth `φ` with
`N(φ) < ∞`. The infimum is over finite `c ≥ 0`. -/
def scalarConstant (N : (S.M → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : ∀ φ, SmoothScalar A₄ φ → N φ < ⊤ →
    eLpNorm (S.len (S.transportScalar φ)) 2 S.dM ≤ c * N φ), (c : ℝ≥0∞)

variable {S} {N : (S.M → ℝ) → ℝ≥0∞} {φ : S.M → ℝ}

/-- A finite infimum is admissible, also for tests with `N(φ) = 0`. -/
theorem scalarConstant_admissible (h : S.scalarConstant N < ⊤) (hφ : SmoothScalar A₄ φ)
    (hN : N φ < ⊤) :
    eLpNorm (S.len (S.transportScalar φ)) 2 S.dM ≤ S.scalarConstant N * N φ := by
  obtain ⟨c₀,hc₀⟩ := iInf_lt_iff.mp h
  obtain ⟨h₀,-⟩ := iInf_lt_iff.mp hc₀
  by_cases hz : N φ = 0
  · have H := h₀ φ hφ hN
    rw [hz,mul_zero] at H ⊢
    exact H
  · rw [← ENNReal.div_le_iff hz hN.ne]
    refine le_iInf₂ fun c hc => ?_
    rw [ENNReal.div_le_iff hz hN.ne]
    exact hc φ hφ hN

/-- A bound for the scalar quantity is the estimate with this constant on the test class. -/
theorem scalarConstant_le {b : ℝ≥0} : S.scalarConstant N ≤ b ↔ ∀ φ, SmoothScalar A₄ φ →
    N φ < ⊤ → eLpNorm (S.len (S.transportScalar φ)) 2 S.dM ≤ b * N φ :=
  ⟨fun h _ hφ hN => (scalarConstant_admissible (h.trans_lt ENNReal.coe_lt_top) hφ hN).trans
    (mul_le_mul_left h _),fun h => iInf₂_le b h⟩

/-- At a positive threshold the extended estimate holds for every smooth function. -/
theorem scalarConstant_extended {b : ℝ≥0} (hb : 0 < b) (h : S.scalarConstant N ≤ b)
    (hφ : SmoothScalar A₄ φ) : eLpNorm (S.len (S.transportScalar φ)) 2 S.dM ≤ b * N φ := by
  by_cases hN : N φ < ⊤
  · exact scalarConstant_le.mp h φ hφ hN
  · rw [not_lt_top_iff.mp hN,ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb.ne')]
    exact le_top

variable (S)

open Classical in
/-- The absolute value of the trilinear integral, `+∞` unless the integrand is integrable. -/
def trilinearValue : ℝ≥0∞ :=
  if Integrable S.trilinear S.dM then ‖∫ p, S.trilinear p ∂S.dM‖ₑ else ⊤

open Classical in
/-- The supremum of the trilinear integrals over regions, `+∞` unless the integrand is integrable
on the full slab. -/
def trilinearSup (O : Set (Set S.M)) : ℝ≥0∞ :=
  if Integrable S.trilinear S.dM then ⨆ Ω ∈ O, ‖∫ p in Ω, S.trilinear p ∂S.dM‖ₑ else ⊤

variable {S}

theorem trilinear_integrable (h : S.trilinearValue < ⊤) : Integrable S.trilinear S.dM := by
  by_contra hn
  rw [trilinearValue,if_neg hn] at h
  exact h.false

/-- If the full slab is one of the regions, a finite value gives integrability on every region,
and conversely integrability on every region is integrability on the slab. -/
theorem trilinearSup_integrable {O : Set (Set S.M)} (hO : univ ∈ O) :
    Integrable S.trilinear S.dM ↔ ∀ Ω ∈ O, IntegrableOn S.trilinear Ω S.dM :=
  ⟨fun h _ _ => h.integrableOn,fun h => integrableOn_univ.mp (h univ hO)⟩

theorem trilinearValue_le {O : Set (Set S.M)} (hO : univ ∈ O) :
    S.trilinearValue ≤ S.trilinearSup O := by
  by_cases h : Integrable S.trilinear S.dM
  · rw [trilinearValue,trilinearSup,if_pos h,if_pos h]
    refine le_iSup₂_of_le univ hO ?_
    rw [Measure.restrict_univ]
  · rw [trilinearSup,if_neg h]
    exact le_top

end Slab

/-- The labels `(B1),…,(B13)`, `(B8')` and `(B13')`. -/
inductive Label
  | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12 | b13 | b8' | b13'
  deriving DecidableEq, Fintype

namespace Label

/-- The labels of the original list. -/
def original : Finset Label := {b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13}

/-- The labels of the corrected list. -/
def corrected : Finset Label := {b1,b2,b3,b4,b5,b6,b7,b8',b9,b10,b11,b12,b13'}

/-- The bounds `b_j(M,ε)`. -/
def bound (M ε : ℝ) : Label → ℝ
  | b1 | b2 | b3 | b4 => M * ε
  | b5 | b6 | b7 | b9 | b10 => M ^ 3 * ε ^ 2
  | b8 | b8' | b11 | b12 => M ^ 2 * ε
  | b13 | b13' => M ^ 4 * ε ^ 3

theorem bound_pos {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (j : Label) : 0 < bound M ε j := by
  cases j <;> simp only [bound] <;> positivity

theorem card_original : original.card = 13 := by decide

theorem card_corrected : corrected.card = 13 := by decide

end Label

open Label

/-- The bootstrap quantities of a framed slab at its final time, for the given face norms and
regions. -/
def Slab.quantity (S : Slab.{u}) (𝒯 : Tests S) : Label → ℝ≥0∞
  | b1 => S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.R)
  | b2 => 𝒯.flux
  | b3 => S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.A) + S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.full S.A))
  | b4 => S.mixed (Ioo 0 S.τ) ⊤ 4 (S.len S.A₀) + S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.grad S.A₀)) +
      S.mixed (Ioo 0 S.τ) 2 ⊤ (S.len S.A₀) + S.mixed (Ioo 0 S.τ) ⊤ 3 (S.len (S.grad S.A₀)) +
      S.mixed (Ioo 0 S.τ) ⊤ (3 / 2) (S.len (S.grad (S.grad S.A₀))) +
      S.mixed (Ioo 0 S.τ) 2 (42 / 13) (S.len (S.time S.A₀)) +
      S.mixed (Ioo 0 S.τ) 2 (14 / 9) (S.len (S.grad (S.time S.A₀)))
  | b5 => eLpNorm (S.len S.transportA) 2 S.dM
  | b6 => S.potentialValue (fun k : Fin 3 × Fin 4 × (Fin 3 × Pair) => [k.1.succ,k.2.1])
      (fun k => k.2.2) fun F => eLpNorm (S.len (S.contract F)) 2 S.dM
  | b7 => S.potentialValue (fun k : Fin 3 × (Fin 3 × Pair) => [k.1.succ]) (fun k => k.2)
      fun F => eLpNorm (S.len (S.contractR F)) 2 S.dM
  | b8 => S.scalarConstant 𝒯.angular
  | b9 => S.dualNorm S.nullA S.τ
  | b10 => S.dualNorm S.crossA S.τ
  | b11 => S.mixed (Ioo 0 S.τ) 2 7 (S.len S.A)
  | b12 => S.potentialValue (fun k : Fin 3 × (Fin 3 × Pair) => [k.1.succ]) (fun k => k.2)
      fun F => S.mixed (Ioo 0 S.τ) 2 7 (S.len F)
  | b13 => S.trilinearValue
  | b8' => S.scalarConstant fun φ => 𝒯.angular φ + 𝒯.energy φ
  | b13' => S.trilinearSup 𝒯.regions

namespace Slab

variable {S : Slab.{u}} {ι : Type*} [Fintype ι]

theorem len_congr {F F' : ι → S.M → ℝ} (h : ∀ a, F a =ᵐ[S.dM] F' a) :
    S.len F =ᵐ[S.dM] S.len F' := by
  filter_upwards [ae_all_iff.mpr h] with p hp
  exact congrArg (fun U : ι → ℝ => √(∑ a, U a ^ 2)) (funext hp)

variable (𝒯 : Tests S)

/-- The quantity (B6) at representatives of the second derivatives of the potential. -/
theorem quantity_b6 {F : Fin 3 × Fin 4 × (Fin 3 × Pair) → S.M → ℝ}
    (hF : S.PotentialDerivative (fun k => [k.1.succ,k.2.1]) (fun k => k.2.2) F) :
    S.quantity 𝒯 b6 = eLpNorm (S.len (S.contract F)) 2 S.dM :=
  potentialValue_eq hF fun F' h => eLpNorm_congr_ae (len_congr fun a => by
    filter_upwards [ae_all_iff.mpr h] with p hp
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hp _))

/-- The quantity (B7) at representatives of the derivatives of the potential. -/
theorem quantity_b7 {F : Fin 3 × (Fin 3 × Pair) → S.M → ℝ}
    (hF : S.PotentialDerivative (fun k => [k.1.succ]) (fun k => k.2) F) :
    S.quantity 𝒯 b7 = eLpNorm (S.len (S.contractR F)) 2 S.dM :=
  potentialValue_eq hF fun F' h => eLpNorm_congr_ae (len_congr fun a => by
    filter_upwards [ae_all_iff.mpr h] with p hp
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hp _))

/-- The quantity (B12) at representatives of the derivatives of the potential. -/
theorem quantity_b12 {F : Fin 3 × (Fin 3 × Pair) → S.M → ℝ}
    (hF : S.PotentialDerivative (fun k => [k.1.succ]) (fun k => k.2) F) :
    S.quantity 𝒯 b12 = S.mixed (Ioo 0 S.τ) 2 7 (S.len F) :=
  potentialValue_eq hF fun _ h => S.mixed_congr (len_congr h) Ioo_subset_Icc_self 2 7

end Slab
end Curvature.Strategy
