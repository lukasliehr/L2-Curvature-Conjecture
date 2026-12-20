import Curvature.DivCurl.Components.Slice
import Curvature.DivCurl.Components.Observer

/-!
# Maximal vacuum curvature components and observer lengths

`st:weighted-divcurl:components`, Lemma 135.8. The curvature is measured
using the observer metric in every ambient slot. The signs in the electric
and Codazzi identities use the actual second form, with its timelike
normal fixed. The compact hypersurface estimates use the same components.
-/

noncomputable section

open Module
open scoped Manifold Topology

namespace Curvature.DivCurl
open Chart Hypersurface

namespace Local

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F)
    (x : E) (e : Basis Spatial ℝ E)

/-- Agreement between the observer contraction of the actual curvature and
the adapted-array formula at the point. -/
theorem observer_eq (hx : x ∈ s.U) (hε : s.ε = -1)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ ℝ F) :
    Observer.contract (Observer.form (s.g (s.L x)).toBilinForm (s.N x)) c
      (curvature s.g (s.L x)).toMultilinearMap (curvature s.g (s.L x)).toMultilinearMap =
      spacetimeNorm (ambient s x e) ^ 2 := by
  obtain ⟨B, hB, hframe⟩ := frame_basis s x e hx hε he
  have hm := observer_contract_eq hframe c (curvature s.g (s.L x)).toMultilinearMap
  rw [hB, frame_zero] at hm
  exact hm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- All conclusions of Lemma 135.8 in the local extension chart. Vacuum
is evaluated at the single point, while maximality is used on the slice
near that point to justify the zero derivative of the mean. -/
theorem maximal_components (hx : x ∈ s.U) (hε : s.ε = -1)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0)
    (hmax : s.mean =ᶠ[𝓝 x] fun _ ↦ 0)
    (hvac : ∀ u v, ricci s.g (s.L x) u v = 0) :
    let R := ambient s x e
    let k := second s x e
    let E₀ := ricciBlock s x e - square k
    let C := codazzi (derivative s x e)
    (∀ v, s.divergence x v = 0) ∧
    (∀ l, divergence (derivative s x e) l = 0) ∧
    scalarCurvature s.h x = blockNorm k ^ 2 ∧
    (∀ j l : Spatial, R 0 j.succ 0 l.succ = E₀ j l) ∧
    (∀ i j l : Spatial, R i.succ j.succ l.succ 0 = -C i j l) ∧
    (∀ i j p l : Spatial, R i.succ j.succ p.succ l.succ =
      intrinsic s x e i j p l + k i p * k j l - k i l * k j p) ∧
    spacetimeNorm R ^ 2 = 4 * blockNorm E₀ ^ 2 + 4 * threeNorm C ^ 2 +
      spatialNorm (spatialBlock R) ^ 2 ∧
    blockNorm E₀ ≤ spacetimeNorm R ∧ threeNorm C ≤ spacetimeNorm R := by
  have h := components s x e hx hε he hmax hvac
  refine ⟨fun v ↦ ?_, h.divergence, h.scalar, h.electric, h.singleNormal,
    h.gauss, h.norm_sq, h.norm_bounds⟩
  have hd : fderiv ℝ s.mean x = 0 := by rw [hmax.fderiv_eq]; simp
  simpa only [hd, zero_apply, sub_zero, hvac, mul_zero] using s.momentum hx e he v

end Local
end Curvature.DivCurl
