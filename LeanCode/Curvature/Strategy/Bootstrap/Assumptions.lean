import Curvature.Strategy.Bootstrap.Phases

/-!
# The bootstrap assumptions

Definition `st:strategyoftheproof:bootstrap`. A convention for the null faces assigns test norms
and regions to every prefix `[0,s]` of a framed slab. The quantities `Φ_j(s)` are the quantities
of the restriction to `[0,s]` at its final time. The bootstrap assumptions with constant `M` bound
`Φ_j(s)` by `b_j(M,ε)` for all `s` and all labels of the original or of the corrected list.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Label

local notation "A₄" => 𝓡∂ 4

universe u

/-- The norms and regions of a convention on every prefix. -/
def Slab.Convention (S : Slab.{u}) : Type u :=
  ∀ s (h₀ : 0 < s) (hs : s ≤ S.τ), Tests (S.restrict h₀ hs)

/-- The broad convention: all weakly regular faces with the constant `C`. -/
def Slab.broad (S : Slab.{u}) (C : ℝ) : S.Convention :=
  fun _ h₀ hs => broadTests C (S.restrict h₀ hs)

/-- The fixed-phase convention. The pair of phases on the full slab is restricted. -/
def Phases.fixed {S : Slab.{u}} (P : Phases S) : S.Convention :=
  fun _ h₀ hs => fixedTests fun σ θ => (P.signed σ θ).restrict h₀ hs

namespace Slab

variable (S : Slab.{u}) (𝒯 : S.Convention)

/-- The quantity `Φ_j(s)`. -/
def Φ (j : Label) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) : ℝ≥0∞ :=
  (S.restrict h₀ hs).quantity (𝒯 s h₀ hs) j

/-- The bootstrap assumptions hold on `[0,τ]` with constant `M`. -/
def Bootstrap (M ε : ℝ) : Prop :=
  ∀ s (h₀ : 0 < s) (hs : s ≤ S.τ), ∀ j ∈ original, S.Φ 𝒯 j h₀ hs ≤ ENNReal.ofReal (bound M ε j)

/-- The corrected bootstrap assumptions hold on `[0,τ]` with constant `M`. In the broad
convention every face under consideration bounds a region. -/
def Corrected (M ε : ℝ) : Prop :=
  ∀ s (h₀ : 0 < s) (hs : s ≤ S.τ), (𝒯 s h₀ hs).covered ∧
    ∀ j ∈ corrected, S.Φ 𝒯 j h₀ hs ≤ ENNReal.ofReal (bound M ε j)

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) {ι : Type*} [Fintype ι]

/-- The full prefix is a region in both conventions. -/
theorem broad_univ (C : ℝ) : univ ∈ (S.broad C s h₀ hs).regions :=
  ⟨s,h₀,le_rfl,Or.inl (S.restrict h₀ hs).cut_last.symm⟩

theorem _root_.Curvature.Strategy.Phases.fixed_univ {S : Slab.{u}} (P : Phases S) {s : ℝ}
    (h₀ : 0 < s) (hs : s ≤ S.τ) : univ ∈ (P.fixed s h₀ hs).regions :=
  ⟨s,h₀,le_rfl,Or.inl (S.restrict h₀ hs).cut_last.symm⟩

theorem prefix_mixed {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (h : ∀ a, V a = U a ∘ S.inc h₀ hs) (p q : ℝ≥0∞) :
    (S.restrict h₀ hs).mixed (Ioo 0 s) p q ((S.restrict h₀ hs).len V) =
      S.mixed (Ioo 0 s) p q (S.len U) := by
  obtain rfl : V = fun a => U a ∘ S.inc h₀ hs := funext h
  exact (congrArg ((S.restrict h₀ hs).mixed (Ioo 0 s) p q) (restrict_len h₀ hs U)).trans
    (S.restrict_mixed h₀ hs measurableSet_Ioo Ioo_subset_Icc_self p q (S.len U))

theorem prefix_total {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (h : ∀ a, V a = U a ∘ S.inc h₀ hs) :
    eLpNorm ((S.restrict h₀ hs).len V) 2 (S.restrict h₀ hs).dM = S.total s (S.len U) := by
  obtain rfl : V = fun a => U a ∘ S.inc h₀ hs := funext h
  rw [restrict_len h₀ hs U]
  exact ((S.restrict h₀ hs).total_last _).symm.trans (S.restrict_total h₀ hs le_rfl (S.len U))

omit [Fintype ι] in
theorem prefix_full {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (h : ∀ a, V a = U a ∘ S.inc h₀ hs) (hU : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 4 × ι) :
    (S.restrict h₀ hs).full V a = S.full U a ∘ S.inc h₀ hs := by
  obtain rfl : V = fun a => U a ∘ S.inc h₀ hs := funext h
  exact restrict_full h₀ hs hU a

omit [Fintype ι] in
theorem prefix_grad {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (h : ∀ a, V a = U a ∘ S.inc h₀ hs) (hU : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 3 × ι) :
    (S.restrict h₀ hs).grad V a = S.grad U a ∘ S.inc h₀ hs := by
  obtain rfl : V = fun a => U a ∘ S.inc h₀ hs := funext h
  exact restrict_grad h₀ hs hU a

omit [Fintype ι] in
theorem prefix_time {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
    (h : ∀ a, V a = U a ∘ S.inc h₀ hs) (hU : ∀ a, SmoothScalar A₄ (U a)) (a : ι) :
    (S.restrict h₀ hs).time V a = S.time U a ∘ S.inc h₀ hs := by
  obtain rfl : V = fun a => U a ∘ S.inc h₀ hs := funext h
  exact restrict_time h₀ hs hU a

/-- The curvature bound on the prefix, with the norms of the full slab. -/
theorem Φ_b1 : S.Φ 𝒯 b1 h₀ hs = S.mixed (Ioo 0 s) ⊤ 2 (S.len S.R) :=
  S.prefix_mixed h₀ hs (S.restrict_R h₀ hs) ⊤ 2

/-- The bounds for the spatial connection on the prefix. -/
theorem Φ_b3 : S.Φ 𝒯 b3 h₀ hs =
    S.mixed (Ioo 0 s) ⊤ 2 (S.len S.A) + S.mixed (Ioo 0 s) ⊤ 2 (S.len (S.full S.A)) :=
  congrArg₂ (· + ·) (S.prefix_mixed h₀ hs (S.restrict_A h₀ hs) _ _)
    (S.prefix_mixed h₀ hs (S.prefix_full h₀ hs (S.restrict_A h₀ hs) S.A_smooth) _ _)

/-- The bounds for the temporal connection on the prefix. -/
theorem Φ_b4 : S.Φ 𝒯 b4 h₀ hs =
    S.mixed (Ioo 0 s) ⊤ 4 (S.len S.A₀) + S.mixed (Ioo 0 s) ⊤ 2 (S.len (S.grad S.A₀)) +
      S.mixed (Ioo 0 s) 2 ⊤ (S.len S.A₀) + S.mixed (Ioo 0 s) ⊤ 3 (S.len (S.grad S.A₀)) +
      S.mixed (Ioo 0 s) ⊤ (3 / 2) (S.len (S.grad (S.grad S.A₀))) +
      S.mixed (Ioo 0 s) 2 (42 / 13) (S.len (S.time S.A₀)) +
      S.mixed (Ioo 0 s) 2 (14 / 9) (S.len (S.grad (S.time S.A₀))) := by
  have h := S.restrict_A₀ h₀ hs
  have hg := S.prefix_grad h₀ hs h S.A₀_smooth
  have ht := S.prefix_time h₀ hs h S.A₀_smooth
  have hgg := S.prefix_grad h₀ hs hg (grad_smooth S.A₀_smooth)
  have hgt := S.prefix_grad h₀ hs ht (time_smooth S.A₀_smooth)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (S.prefix_mixed h₀ hs h _ _)
      (S.prefix_mixed h₀ hs hg _ _)) (S.prefix_mixed h₀ hs h _ _))
      (S.prefix_mixed h₀ hs hg _ _)) (S.prefix_mixed h₀ hs hgg _ _))
      (S.prefix_mixed h₀ hs ht _ _)) (S.prefix_mixed h₀ hs hgt _ _)

theorem Φ_b5 : S.Φ 𝒯 b5 h₀ hs = S.total s (S.len S.transportA) :=
  S.prefix_total h₀ hs (S.restrict_transportA h₀ hs)

theorem Φ_b9 : S.Φ 𝒯 b9 h₀ hs = S.dualNorm S.nullA s :=
  (congrArg (fun Z => (S.restrict h₀ hs).dualNorm Z s) (funext (S.restrict_nullA h₀ hs))).trans
    (S.restrict_dualNorm h₀ hs S.nullA le_rfl)

theorem Φ_b10 : S.Φ 𝒯 b10 h₀ hs = S.dualNorm S.crossA s :=
  (congrArg (fun Z => (S.restrict h₀ hs).dualNorm Z s) (funext (S.restrict_crossA h₀ hs))).trans
    (S.restrict_dualNorm h₀ hs S.crossA le_rfl)

theorem Φ_b11 : S.Φ 𝒯 b11 h₀ hs = S.mixed (Ioo 0 s) 2 7 (S.len S.A) :=
  S.prefix_mixed h₀ hs (S.restrict_A h₀ hs) _ _

variable {S 𝒯} {M ε : ℝ}

/-- The scalar estimate of the original list for every smooth function on a prefix. -/
theorem Bootstrap.scalar (h : S.Bootstrap 𝒯 M ε) (hM : 0 < M) (hε : 0 < ε)
    {φ : (S.restrict h₀ hs).M → ℝ} (hφ : SmoothScalar A₄ φ) :
    eLpNorm ((S.restrict h₀ hs).len ((S.restrict h₀ hs).transportScalar φ)) 2
      (S.restrict h₀ hs).dM ≤ ENNReal.ofReal (M ^ 2 * ε) * (𝒯 s h₀ hs).angular φ :=
  scalarConstant_extended (Real.toNNReal_pos.mpr (by positivity))
    (h s h₀ hs b8 (by decide)) hφ

/-- The scalar estimate of the corrected list for every smooth function on a prefix. -/
theorem Corrected.scalar (h : S.Corrected 𝒯 M ε) (hM : 0 < M) (hε : 0 < ε)
    {φ : (S.restrict h₀ hs).M → ℝ} (hφ : SmoothScalar A₄ φ) :
    eLpNorm ((S.restrict h₀ hs).len ((S.restrict h₀ hs).transportScalar φ)) 2
      (S.restrict h₀ hs).dM ≤
        ENNReal.ofReal (M ^ 2 * ε) * ((𝒯 s h₀ hs).angular φ + (𝒯 s h₀ hs).energy φ) :=
  scalarConstant_extended (N := fun φ => (𝒯 s h₀ hs).angular φ + (𝒯 s h₀ hs).energy φ)
    (Real.toNNReal_pos.mpr (by positivity)) ((h s h₀ hs).2 b8' (by decide)) hφ

/-- The trilinear estimate of the corrected list on every region. -/
theorem Corrected.region (h : S.Corrected 𝒯 M ε) {Ω : Set (S.restrict h₀ hs).M}
    (hΩ : Ω ∈ (𝒯 s h₀ hs).regions) :
    IntegrableOn (S.restrict h₀ hs).trilinear Ω (S.restrict h₀ hs).dM ∧
      ‖∫ p in Ω, (S.restrict h₀ hs).trilinear p ∂(S.restrict h₀ hs).dM‖ₑ ≤
        ENNReal.ofReal (M ^ 4 * ε ^ 3) := by
  have H : (S.restrict h₀ hs).trilinearSup (𝒯 s h₀ hs).regions ≤ ENNReal.ofReal (M ^ 4 * ε ^ 3) :=
    (h s h₀ hs).2 b13' (by decide)
  by_cases hi : Integrable (S.restrict h₀ hs).trilinear (S.restrict h₀ hs).dM
  · rw [trilinearSup,if_pos hi] at H
    exact ⟨hi.integrableOn,(le_iSup₂ (f := fun Ω' (_ : Ω' ∈ (𝒯 s h₀ hs).regions) =>
      ‖∫ p in Ω', (S.restrict h₀ hs).trilinear p ∂(S.restrict h₀ hs).dM‖ₑ) Ω hΩ).trans H⟩
  · rw [trilinearSup,if_neg hi] at H
    exact absurd H (not_le.mpr ENNReal.ofReal_lt_top)

end Slab
end Curvature.Strategy
