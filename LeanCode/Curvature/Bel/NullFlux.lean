import Curvature.Bel.Null.Flux

/-!
# Null flux in the geometric observer norm

Proposition 19.14 (`sc:bel:null-flux`). Insert the outgoing vector in
the last covariant slot. Its norm uses the observer metric on all three
remaining slots, with no alternating factorial.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Bel

open Null

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : DivCurl.TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem TFrame.null_flux (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) :
    letI := tangent_finite I p
    let L := hg.flat p
    let q := value (Q L w F) T T T (outgoing b)
    q = 1/4 * squareSq (Null.alpha b F) +
      3/2 * vectorSq (beta b F) + 1/2 * vectorSq (betaBar b F) +
      3/2 * (rho b F ^ 2 + sigma b F L w ^ 2) ∧
    hg.observerNorm h.future.2 (insertLast F (outgoing b)) ^ 2 = 4 * q ∧
    1/4 * good b F L w ≤ q ∧ q ≤ 3/2 * good b F L w ∧
    Q L w (leftDual L w F) = Q L w F ∧
    hg.observerNorm h.future.2 (insertLast (leftDual L w F) (outgoing b)) =
      hg.observerNorm h.future.2 (insertLast F (outgoing b)) := by
  letI := tangent_finite I p
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  have hd : value (Q (hg.flat p) w F) T T T (outgoing b) = density b F (hg.flat p) w := by
    rw [density,h.head]
  have hc := flux_bounds hF hb h.positive
  have hq := dual_Q hF hb h.positive
  dsimp only
  rw [hd]
  refine ⟨good_flux hF hb h.positive,?_,hc.1,hc.2,hq,?_⟩
  · rw [h.observer_three,contracted_eq,contraction_flux hF hb h.positive]
  · have hn (A : Tensor (TangentSpace I p) 0 3) : 0 ≤ hg.observerNorm h.future.2 A :=
      Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (hn _) (hn _)).mp
    rw [h.observer_three,h.observer_three,contracted_eq,contracted_eq,
      contraction_flux (hF.dual hb h.positive) hb h.positive,contraction_flux hF hb h.positive,
      density,density,hq]

end Curvature.Bel
