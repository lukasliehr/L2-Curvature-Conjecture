import Curvature.Parabolic.SmoothGraph.Family
import Curvature.Parabolic.Pointwise

/-!
# All orders from a translated primitive

Theorem 20.14 (`sc:parabolic:smooth-graph`). One family realizes
the same time jets at every integer spatial order. The order-four
path is the given path, including every time and both endpoints.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
open Sobolev (Domain Hs MultiIndex)
open Pointwise (Family Point strip)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {hT : 0 < T} {Λ : Set E} {U : Input E T} {f : Args E → H 4}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def readFour : H ((4:ℕ):ℝ) →L[ℝ] H 4 := realLower (by norm_num) 2 ℝ

theorem readFour_eq {u : H ((4:ℕ):ℝ)} {v : H 4} (h : low 4 u = base v) :
    readFour u = v := by
  apply realLower_injective (by norm_num : (0:ℝ) ≤ 4)
  rw [readFour,realLower_trans]
  exact h

theorem all_orders (h : Primitive hT Λ U f) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (ht : Translated Λ U)
    (hf : ContDiffOn ℝ ∞ f (region Λ)) :
    ∃ A : Family hT (Λ ×ˢ ball (0 : Domain 2) 1),
      (∀ l p, p ∈ Λ ×ˢ ball 0 1 → ∀ t, readFour (A.V l 4 p t) = timeJet hT U l p t) ∧
      (∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Icc (0:ℝ) T, ∀ y,
        A.value (p,t.val,y) = Hs.realRepresentative (U p t) y) ∧
      (∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Icc (0:ℝ) T, ∀ y,
        A.timeValue 1 (p,t.val,y) = Hs.realRepresentative (rhs f U p t) y) := by
  obtain ⟨A,hA⟩ := family h ho hu ht hf
  have he (l p) (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc (0:ℝ) T) (y) :
      A.timeValue l (p,t.val,y) = Hs.realRepresentative (timeJet hT U l p t) y := by
    rw [A.eval l (j := 4) (by decide) hp t y,← readFour_eq (hA l p hp t),readFour,
      realLower_value (by norm_num)]
  refine ⟨A,fun l p hp t => readFour_eq (hA l p hp t),fun p hp t y => he 0 p hp t y,?_⟩
  intro p hp t y
  rw [he 1 p hp t y,timeJet,timeJet,(h.rate hf).next_eq hp]

variable [FiniteDimensional ℝ E]

theorem smooth_graph (h : Primitive hT Λ U f) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (ht : Translated Λ U)
    (hf : ContDiffOn ℝ ∞ f (region Λ)) :
    ∃ A : Family hT (Λ ×ˢ ball (0 : Domain 2) 1),
      (∀ l p, p ∈ Λ ×ˢ ball 0 1 → ∀ t, readFour (A.V l 4 p t) = timeJet hT U l p t) ∧
      (∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Icc (0:ℝ) T, ∀ y,
        A.value (p,t.val,y) = Hs.realRepresentative (U p t) y) ∧
      (∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Icc (0:ℝ) T, ∀ y,
        A.timeValue 1 (p,t.val,y) = Hs.realRepresentative (rhs f U p t) y) ∧
      ContDiffOn ℝ ∞ A.value (strip 0 T (Λ ×ˢ ball 0 1)) ∧
      ∀ K, IsCompact K → K ⊆ Λ ×ˢ ball 0 1 →
        ∀ {d : ℕ} (e : Fin d → Point (E × Domain 2)) (α : MultiIndex d),
          ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip 0 T K,
            ‖Mixed.derivsWithin e α A.value (strip 0 T (Λ ×ˢ ball 0 1)) z‖ ≤ B := by
  obtain ⟨A,ha,hb,hc⟩ := all_orders h ho hu ht hf
  exact ⟨A,ha,hb,hc,A.joint,fun _ hk hs _ e α => (A.mixed hk hs e α).2⟩

end Curvature.Parabolic.SmoothGraph
