import Curvature.DivCurl.Current.Field
import Curvature.Tensor.Derivative.Metric

/-!
# Covariant product rule for the contracted current

Part 20, Corollary 135.9 (`lem:divcurl:spacetime`). Metric compatibility
commutes differentiation with both index raisings of the first factor
and with the final raising of the covector. Differentiating the product
leaves exactly two terms, before any choice of frame.
-/

open Filter Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl

open Tensor

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
    {U : Set M} {p : M}
local notation "I" => 𝓘(ℝ, E)

set_option maxRecDepth 8192 in
theorem covAlong_current {g : BilinearField I M} (hg : SmoothMetric I g)
    (X : TangentField E M) {K : Field E M 0 2} {D : Field E M 0 3}
    (ho : IsOpen U) (hp : p ∈ U) (hK : RegularOn b ∞ K U) (hD : RegularOn b ∞ D U) :
    covAlong b hg X (fun x ↦ pointCurrent (hg.flat x) (K x) (D x)) p =
      pointCurrent (hg.flat p) (covAlong b hg X K p) (D p) +
      pointCurrent (hg.flat p) (K p) (covAlong b hg X D p) := by
  let k₁ : Field E M 1 1 := (hg.lowerSlot 0 0).symm K
  let k₂ : Field E M 2 0 := (hg.lowerSlot 1 0).symm k₁
  let P : Field E M 2 3 := fun x ↦ product (r := 2) (s := 0) (r' := 0) (s' := 3) (k₂ x) (D x)
  let A : Field E M 1 2 := fun x ↦ contract 0 0 (P x)
  let B : Field E M 0 1 := fun x ↦ contract 0 1 (A x)
  have h₁ : RegularOn b ∞ k₁ U := hg.smooth_raiseSlot b 0 0 hK
  have h₂ : RegularOn b ∞ k₂ U := hg.smooth_raiseSlot b 1 0 h₁
  have hP : RegularOn b ∞ P U := h₂.product hD
  have hA : RegularOn b ∞ A U := hP.contract 0 0
  have hB : RegularOn b ∞ B U := hA.contract 0 1
  have he : (fun x ↦ pointCurrent (hg.flat x) (K x) (D x)) =
      (hg.lowerSlot (0 : Fin 1) 0).symm B := by funext x; rfl
  have hb : covAlong b hg X B p = contract 0 1 (covAlong b hg X A p) :=
    covAlong_contract hg X ho hp hA 0 1
  have ha : covAlong b hg X A p = contract 0 0 (covAlong b hg X P p) :=
    covAlong_contract hg X ho hp hP 0 0
  have hprod : covAlong b hg X P p =
      product (covAlong b hg X k₂ p) (D p) + product (k₂ p) (covAlong b hg X D p) :=
    covAlong_product hg X ho hp h₂ hD
  have hk : covAlong b hg X k₂ p = raiseBoth (hg.flat p) (covAlong b hg X K p) := by
    unfold k₂
    rw [covAlong_raiseSlot hg X ho hp h₁]
    unfold k₁
    rw [covAlong_raiseSlot hg X ho hp hK]
    rfl
  rw [he, covAlong_raiseSlot hg X ho hp hB, hb, ha, hprod, hk,
    map_add, map_add, map_add]
  rfl

theorem covAt_current {g : BilinearField I M} (hg : SmoothMetric I g)
    {K : Field E M 0 2} {D : Field E M 0 3}
    (ho : IsOpen U) (hp : p ∈ U) (hK : RegularOn b ∞ K U) (hD : RegularOn b ∞ D U)
    (v : TangentSpace I p) :
    covAt b hg (fun x ↦ pointCurrent (hg.flat x) (K x) (D x)) p v =
      pointCurrent (hg.flat p) (covAt b hg K p v) (D p) +
      pointCurrent (hg.flat p) (K p) (covAt b hg D p v) := by
  classical
  let X : TangentField E M := Function.update (0 : TangentField E M) p v
  have h := covAlong_current hg X ho hp hK hD
  rw [covAlong, covAlong, covAlong, show X p = v from Function.update_self ..] at h
  exact h

end Curvature.DivCurl
