import Curvature.Parabolic.SmoothGraph.Arguments

/-!
# All time orders from a continuous primitive

The primitive is an equality in H⁴ on the closed interval. At
each step the new derivative is the same continuous path as the
one determined by the one-sided quotients.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
open Sobolev (Domain Hs)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {hT : 0 < T} {Λ : Set E} {U : Input E T} {f : Args E → H 4}

def Primitive (hT : 0 < T) (Λ : Set E) (U : Input E T) (f : Args E → H 4) : Prop :=
  ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Icc (0:ℝ) T,
    U p t = U p ⟨0,left_mem_Icc.mpr hT.le⟩ +
      ∫ s in (0:ℝ)..(t:ℝ), f (extend hT.le (arguments U p) s)

theorem Primitive.rate (h : Primitive hT Λ U f) (hf : ContDiffOn ℝ ∞ f (region Λ)) :
    Rate hT (Λ ×ˢ ball 0 1) U (rhs f U) := by
  intro p hp t
  let a : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr hT.le⟩
  let V := rhs f U p
  have he : extend hT.le (U p) =
      fun s => U p a + extend hT.le (CurveIntegral.primitive hT.le a V) s := by
    have hv : extend hT.le V = fun s => f (extend hT.le (arguments U p) s) :=
      funext fun _ => rhs_apply hf hp _
    have hi (r : Icc (0:ℝ) T) :
        U p r = U p a + CurveIntegral.primitive hT.le a V r := by
      rw [CurveIntegral.primitive_apply,CurveIntegral.integral,hv]
      exact h p hp r
    exact funext fun _ => hi _
  rw [he]
  exact (CurveIntegral.primitive_hasDerivWithinAt hT.le a V t).const_add (U p a)

theorem Primitive.steps (h : Primitive hT Λ U f) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (hf : ContDiffOn ℝ ∞ f (region Λ))
    (n : ℕ) : Steps hT (Λ ×ˢ ball 0 1) n U := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Steps]
    exact ⟨hu,_,h.rate hf,ih.rhs ho hf⟩

def timeJet (hT : 0 < T) (U : Input E T) : ℕ → Input E T
  | 0 => U
  | n+1 => nextPath hT (timeJet hT U n)

theorem Primitive.time (h : Primitive hT Λ U f) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (hf : ContDiffOn ℝ ∞ f (region Λ))
    (l : ℕ) :
    ContDiffOn ℝ ∞ (timeJet hT U l) (Λ ×ˢ ball 0 1) ∧
    Rate hT (Λ ×ˢ ball 0 1) (timeJet hT U l) (timeJet hT U (l+1)) := by
  have hs (m n : ℕ) : Steps hT (Λ ×ˢ ball 0 1) n (timeJet hT U m) := by
    induction m generalizing n with
    | zero => exact h.steps ho hu hf n
    | succ m ih => exact (ih (n+1)).next.2
  exact ⟨(hs l 0).smooth,(hs l 1).next.1⟩

end Curvature.Parabolic.SmoothGraph
