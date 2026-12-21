import Curvature.Bel.Causal.Bounds
import Curvature.Geometry.ObserverComparison.Transition

/-!
# Comparison of Bel–Robinson energies for two observers

Proposition 19.16 (`sc:bel:causal`), part (c). The ordered tensor
comparison is applied at rank four with the actual two observers.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel.TFrame
open DivCurl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4} {X : TangentSpace I p}
    (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F)
include h hF

theorem unit_comparison (hx : FutureUnit o X) :
    letI := tangent_finite I p
    let a := -g p T X
    let q := value (Q (hg.flat p) w F) T T T X
    (16*a)⁻¹ * hg.observerNorm h.future.2 F ^ 2 ≤ q ∧
      q ≤ a/4 * hg.observerNorm h.future.2 F ^ 2 ∧
      (16*a)⁻¹ * ((1+4*a^2)^4)⁻¹ * hg.observerNorm hx.2 F ^ 2 ≤ q ∧
      q ≤ a/4 * (1+4*a^2)^4 * hg.observerNorm hx.2 F ^ 2 := by
  letI := tangent_finite I p
  let a := -g p T X
  have ha : 0 < a := neg_pos.mpr (h.future.negative hg hx)
  have he := (h.energy_density hg hF).2
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  rw [entries_leftDual hb h.positive,(IsWeyl.entries hF hb).dual_blocks.1] at he
  have hc := h.unit_bound hg hF hx
  dsimp only at hc
  rw [he] at hc
  have lo : ∀ s : ℝ, (2*a)⁻¹ * (1/8*s) = (16*a)⁻¹ * s := by
    intro s; field_simp; ring
  have hi : ∀ s : ℝ, 2*a * (1/8*s) = a/4 * s := by intro s; ring
  rw [lo,hi] at hc
  have ho := hg.observerSquared_comparison h.future.2 hx.2 (h.future.negative hg hx) F
  dsimp only at ho
  rw [← hg.observerNorm_sq,← hg.observerNorm_sq] at ho
  refine ⟨hc.1,hc.2,?_,?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ho.1 (show 0 ≤ (16*a)⁻¹ by positivity)).trans hc.1
  · rw [mul_assoc]
    exact hc.2.trans (mul_le_mul_of_nonneg_left ho.2 (show 0 ≤ a/4 by positivity))

end Curvature.Bel.TFrame
