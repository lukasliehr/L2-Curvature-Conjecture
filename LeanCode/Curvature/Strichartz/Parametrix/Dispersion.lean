import Curvature.Analysis.Sublevel
import Curvature.Dispersive.TwoPoint.Gradient
import Curvature.Dispersive.TwoPoint.Sublevel
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# Dispersion for a signed branch

Lemma `st:fd152-1:dispersion`. If `σu` satisfies (D1) to (D5) with a tolerance `0 ≤ ε ≤ 1/800` and
is `δ`-aligned with `0 < δ ≤ 1/50`, then `u` satisfies (Amp) with constant `2` and (Disp) with
constant `60π`. The two points are ordered in time, the bound for the angular gradient at a
maximizing direction gives the measure of the sublevels, and the layer cake formula gives the
kernel bound.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Real Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

/-- The kernel bound for two points in the order of time. -/
theorem kernel_ordered {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {v : M × Sphere → ℝ}
    {h : Dispersive.PhaseFamily (V := V) I g J t P j o v} (D : Dispersive.TwoPoint h) {ε δ : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50) (H₁ : h.D1 (Icc D.start.val D.stop.val))
    (H₂ : h.D2 (Icc D.start.val D.stop.val) ε) (H₃ : h.D3 (Icc D.start.val D.stop.val) ε)
    (H₄ : h.D4 (Icc D.start.val D.stop.val) ε)
    (A : Dispersive.Aligned h (Icc D.start.val D.stop.val) δ) (y : P D.stop) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ θ, 1 / (1 + Λ ^ 2 * D.G y θ ^ 2) ∂Angular.σ ≤ 60 * π / (Λ * D.R) := by
  obtain ⟨θ₀,hθ⟩ := D.exists_maximizing y
  obtain ⟨h₁,-,h₃⟩ := D.gradient h₀ hε hδ H₁ H₂ H₃ H₄ A hθ
  have hR := D.R_pos
  have hℓ : 0 < D.ℓ θ₀ := by linarith
  have B : Dispersive.Sublevel.Bound (D.G y) θ₀ (D.m y) (D.ℓ θ₀) :=
    ⟨(D.G_smooth y).of_le (by simp),hθ,D.le_m y,hℓ,fun θ v hv =>
      (h₃ θ v hv).trans_eq (by ring)⟩
  have hs (r : ℝ) (hr : 0 < r) : Angular.σ.real {θ | |D.G y θ| ≤ r} ≤ 30 * π * r / D.R := by
    refine ((Dispersive.Sublevel.sublevel B hr).trans (min_le_right _ _)).trans ?_
    rw [div_le_div_iff₀ hℓ hR]
    have hp : 0 ≤ 15 * π * r := by positivity
    nlinarith
  have hk := dispersive_layer_cake (D.G_smooth y).continuous.measurable hR
    (by positivity : 0 < 30 * π) hs hΛ
  exact hk.trans_eq (by ring)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase A₄ g t σ u)
include h U

/-- Lemma `st:fd152-1:dispersion`. -/
theorem dispersion {ε δ : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50)
    (H₁ : (U.family h.slab.timeSlab).D1 J.carrier) (H₂ : (U.family h.slab.timeSlab).D2 J.carrier ε)
    (H₃ : (U.family h.slab.timeSlab).D3 J.carrier ε)
    (H₄ : (U.family h.slab.timeSlab).D4 J.carrier ε) (H₅ : (U.family h.slab.timeSlab).D5 J.carrier)
    (A : Dispersive.Aligned (U.family h.slab.timeSlab) J.carrier δ) :
    Inputs.Amp U 2 ∧ Inputs.Disp t u (60 * ⟨π,Real.pi_pos.le⟩) := by
  have hv (p : M) : t p ∈ J.carrier := h.slab.values p
  have hσ := U.sign_sq
  refine ⟨⟨one_le_two,fun p θ => ?_⟩,?_⟩
  · have hb := H₂ p (hv p) θ
    rw [Dispersive.PhaseFamily.D2At,(U.family_fields h.slab.timeSlab p θ).1] at hb
    have hn : 0 ≤ ‖(U.family h.slab.timeSlab).db p θ‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    have hc := abs_le.mp (show |U.b p θ - 1| ≤ ε by linarith)
    rw [NNReal.coe_ofNat]
    exact ⟨by linarith [hc.1],by linarith [hc.2]⟩
  · have key (x y : M) (hxy : t x < t y) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
        ∫ θ, 1 / (1 + Λ ^ 2 * (u (y,θ) - u (x,θ)) ^ 2) ∂Angular.σ ≤
          60 * π / (Λ * (t y - t x)) := by
      have hK : Icc (t x) (t y) ⊆ J.carrier := J.connected.out (hv x) (hv y)
      let D : Dispersive.TwoPoint (U.family h.slab.timeSlab) :=
        ⟨⟨t x,hv x⟩,⟨t y,hv y⟩,hxy,fun r hr => H₅ r (hK hr),⟨x,rfl⟩⟩
      have hk := kernel_ordered D h₀ hε hδ (fun p hp => H₁ p (hK hp)) (fun p hp => H₂ p (hK hp))
        (fun p hp => H₃ p (hK hp)) (fun p hp => H₄ p (hK hp))
        (A.mono ordConnected_Icc hK le_rfl A.small) ⟨y,rfl⟩ (zero_lt_one.trans_le hΛ)
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun θ => ?_)) hk
      have he : D.G ⟨y,rfl⟩ θ ^ 2 = (u (y,θ) - u (x,θ)) ^ 2 := by
        change (σ * u (y,θ) - σ * u (x,θ)) ^ 2 = _
        linear_combination (u (y,θ) - u (x,θ)) ^ 2 * hσ
      simp only [he]
    intro x y hxy Λ hΛ
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · rw [abs_of_neg (sub_neg.mpr hlt),neg_sub]
      exact key x y hlt hΛ
    · rw [abs_of_pos (sub_pos.mpr hlt)]
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun θ => ?_)) (key y x hlt hΛ)
      simp only [show (u (y,θ) - u (x,θ)) ^ 2 = (u (x,θ) - u (y,θ)) ^ 2 by ring]

end Curvature.Strichartz
