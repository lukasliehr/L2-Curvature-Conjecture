import Curvature.Einstein.State.Commutator.Estimate
import Curvature.Einstein.State.Metric

/-!
# Uniform commutator bound for smooth frozen iterates

Lemma `st:fd029-1:normalized-energy`. The bound is fixed before T,
the paths, and the slice are chosen. The H² hypothesis on the unknown
field Y is only needed when the differentiated energy has order at
least three. At order two the estimate is linear in its unrestricted
H² norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration
open Sobolev (axis MultiIndex indices)
open Reduction (E State)

namespace Commutator
variable {K L : Region} {T t H : ℝ} {r : ℕ} {G : Field E} {V Y : Field State}

def atTime (h : SmoothPath K L T G V) (hY : Curve (Icc (-T) T) ⊤ Y)
    (ht : t ∈ Icc (-T) T) : Slice L :=
  ⟨G t,V t,Y t,h.values t ht,h.smooth_space ht,h.smooth.smooth ht,hY.smooth ht,
    fun x => (h.gradient t ht x).2⟩

theorem atTime_control (h : SmoothPath K L T G V) (hY : Curve (Icc (-T) T) ⊤ Y)
    (ht : t ∈ Icc (-T) T) (hv : size 2 (V t) ≤ H) (hy : 3 ≤ r → size 2 (Y t) ≤ H) :
    Control r H (atTime h hY ht) :=
  ⟨h.smooth.memSobolev r ht,hY.memSobolev r ht,hv,hy⟩

theorem forcing_atTime (h : SmoothPath K L T G V) (hY : Curve (Icc (-T) T) ⊤ Y)
    (ht : t ∈ Icc (-T) T) (α : MultiIndex 3) :
    forcing α (atTime h hY ht) =
      fun x => Reduction.A₀ (G t x) (jets α (rhs G V Y) t x +
        ∑ j, Reduction.P (G t x) j (fderiv ℝ (jets α Y t) x (axis j))) := by
  unfold forcing source principal atTime jets rhs spatial
  rfl

theorem high_atTime (h : SmoothPath K L T G V) (hY : Curve (Icc (-T) T) ⊤ Y)
    (ht : t ∈ Icc (-T) T) (r : ℕ) :
    high r (atTime h hY ht) = size r (V t) + size r (Y t) := rfl

end Commutator

/-- Per-index estimate in the extended nonnegative reals. In
particular, passage to a real norm in the square sum is legitimate. -/
theorem commutator_estimate (K L : Region) (r : ℕ) (hr : 2 ≤ r) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C : MultiIndex 3 → ℝ, (∀ α, 0 ≤ C α) ∧ ∀ α ∈ indices 3 r,
      ∀ {T : ℝ} {G : Field E} {V Y : Field State} {t : ℝ},
      SmoothPath K L T G V → Curve (Icc (-T) T) ⊤ Y → t ∈ Icc (-T) T →
      size 2 (V t) ≤ H → (3 ≤ r → size 2 (Y t) ≤ H) →
      eLpNorm (fun x => Reduction.A₀ (G t x) (jets α (rhs G V Y) t x +
        ∑ j, Reduction.P (G t x) j (fderiv ℝ (jets α Y t) x (axis j)))) 2 volume ≤
        ENNReal.ofReal (C α * (size r (V t) + size r (Y t))) := by
  obtain ⟨C,hC,hc⟩ := Commutator.constants L hr hH
  refine ⟨C,hC,?_⟩
  intro α ha T G V Y t h hY ht hv hy
  simpa only [Commutator.forcing_atTime,Commutator.high_atTime] using
    hc α ha _ (Commutator.atTime_control h hY ht hv hy)

theorem commutator_bound (K L : Region) (r : ℕ) (hr : 2 ≤ r) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {G : Field E} {V Y : Field State} {t : ℝ},
      SmoothPath K L T G V → Curve (Icc (-T) T) ⊤ Y → t ∈ Icc (-T) T →
      size 2 (V t) ≤ H → (3 ≤ r → size 2 (Y t) ≤ H) →
      Real.sqrt (∑ α ∈ indices 3 r,
        (eLpNorm (fun x => Reduction.A₀ (G t x) (jets α (rhs G V Y) t x +
          ∑ j, Reduction.P (G t x) j (fderiv ℝ (jets α Y t) x (axis j)))) 2 volume).toReal ^ 2)
        ≤ C * (size r (V t) + size r (Y t)) := by
  obtain ⟨C,hC,hc⟩ := Commutator.square_sum L hr hH
  refine ⟨C,hC,?_⟩
  intro T G V Y t h hY ht hv hy
  simpa only [Commutator.forcing_atTime,Commutator.high_atTime] using
    hc _ (Commutator.atTime_control h hY ht hv hy)

end Curvature.Einstein.Iteration
