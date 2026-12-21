import Curvature.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Scalar implicit graphs on Cartesian open sets

Lemma 45.7 (`st:xb-057:scalar-implicit`). The graph is unique on
the chosen parameter neighbourhood, with no restriction on its
extension away from that set. Both partial derivatives in the
formula are ordinary derivatives of the indicated slices.
-/

open Set
open scoped ContDiff

namespace Curvature.Initial

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem scalar_implicit {G : P × ℝ → ℝ} {O : Set (P × ℝ)} {p : P} {t₀ : ℝ}
    (ho : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) (hp : (p,t₀) ∈ O) (hz : G (p,t₀) = 0)
    (ha : deriv (fun t => G (p,t)) t₀ ≠ 0) :
    ∃ (U : Set P) (V : Set ℝ) (φ : P → ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ t₀ ∈ V ∧ U ×ˢ V ⊆ O ∧
      MapsTo φ U V ∧ ContDiffOn ℝ ∞ φ U ∧ φ p = t₀ ∧
      (∀ q ∈ U, ∀ t ∈ V, G (q,t) = 0 ↔ t = φ q) ∧
      (∀ ψ : P → ℝ, MapsTo ψ U V → (∀ q ∈ U, G (q,ψ q) = 0) → EqOn ψ φ U) ∧
      fderiv ℝ φ p = -(deriv (fun t => G (p,t)) t₀)⁻¹ • fderiv ℝ (fun q => G (q,t₀)) p := by
  let a := deriv (fun t => G (p,t)) t₀
  let B := (fderiv ℝ G (p,t₀)).comp (ContinuousLinearMap.inr ℝ P ℝ)
  have hd := ((hG.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have ht : a = B 1 :=
    (hd.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ p).prodMk (hasDerivAt_id' t₀))).deriv
  have hb (t : ℝ) : B t = a * t := by
    rw [ht,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  have hi : B.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro t
      change B (a⁻¹ * t) = t
      rw [hb,mul_inv_cancel_left₀ ha]
    · apply ContinuousLinearMap.ext
      intro t
      change a⁻¹ * B t = t
      rw [hb,inv_mul_cancel_left₀ ha]
  obtain ⟨U,V,φ,hU,hpU,hV,htV,hUV,hφ,hc,he,hgraph,hD⟩ :=
    Calculus.implicit_graph ho hG (by simp) hp hz hi
  refine ⟨U,V,φ,hU,hpU,hV,htV,hUV,hφ,hc,he,hgraph,
    fun ψ hψ h q hq => (hgraph q hq _ (hψ hq)).mp (h q hq),?_⟩
  have hq : fderiv ℝ (fun q => G (q,t₀)) p =
      (fderiv ℝ G (p,t₀)).comp (ContinuousLinearMap.inl ℝ P ℝ) :=
    (hd.comp p (hasFDerivAt_prodMk_left p t₀)).fderiv
  rw [hq]
  apply ContinuousLinearMap.ext
  intro v
  have h : B (fderiv ℝ φ p v) = -fderiv ℝ G (p,t₀) (v,0) := DFunLike.congr_fun hD v
  rw [hb] at h
  change _ = -a⁻¹ * fderiv ℝ G (p,t₀) (v,0)
  rw [neg_mul,← mul_neg,← h,inv_mul_cancel_left₀ ha]

end Curvature.Initial
