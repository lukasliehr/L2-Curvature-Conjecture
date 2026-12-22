import Curvature.Optical.ParallelFrame.Connection
import Curvature.Optical.ParallelFrame.Extension
import Curvature.Optical.ParallelFrame.Uniform
import Curvature.Optical.Transported.Metric

/-!
# Parallel evolution for a transported face

For `st:fd096-1:frame-evolution` the comparable plane metric used
in the integral estimates agrees with the geometric metric on the
given strip. The derivative statements need no agreement outside it.
-/

open Filter Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Heat.Plane (Comparable)
open ParallelFrame

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} {d : ClosedData 0 s E M} {x : ℝ × X → M} {u : ℝ}
    (P : Transported d univ x u) {Q : ℝ → Comparable Λ} {e₀ : X → Basis₂}
    (he : ∀ z ∈ strip s, (Q z.1).g z.2 = P.γ z)

theorem Dt_γ {z : ℝ × X} (hz : z ∈ strip s) :
    P.Dt (fun y => Tensor.ofBilinear (P.γ y).toBilinForm) z = 0 :=
  dt_metric (γ := P.γ) (x := z.2) d.lt hz.1 (P.compatible ⟨hz,mem_univ _⟩)

theorem Dt_coordinate {z : ℝ × X} (hz : z ∈ strip s) (i : Fin 2) :
    Tensor.vectorEquiv X (P.Dt (Sharp.Frame.SlabField.coordinate i) z) = P.A z (basis i) :=
  dt_coordinate d.lt hz.1 P.A z.2 i

include he

theorem plane_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × X => (Q z.1).g z.2) (strip s) :=
  (show ContDiffOn ℝ ∞ P.γ (strip s) from fun _ hz =>
    (P.smooth_γ ⟨hz,mem_univ _⟩).regular hz).congr he

theorem plane_raise (z : ℝ × X) (hz : z ∈ strip s) (v w : X) :
    (Q z.1).g z.2 (P.A z v) w = bilinear (P.K z) v w := by
  rw [he z hz]
  exact P.A_apply ⟨hz,mem_univ _⟩ _ _

theorem plane_derivative (t : ℝ) (ht : t ∈ Icc 0 s) (y v w : X) :
    HasDerivWithinAt (fun r => (Q r).g y v w) (2 * bilinear (P.K (t,y)) v w) (Icc 0 s) t := by
  have hh (r) (hr : r ∈ Icc 0 s) : (Q r).g y v w = P.γ (r,y) v w := by
    rw [show (Q r).g y = _ from he (r,y) ⟨hr,mem_univ _⟩]
  exact (P.metric_derivative (z := (t,y)) ⟨⟨ht,mem_univ _⟩,mem_univ _⟩ v w).congr hh (hh t ht)

theorem plane_evolution (hi : ∀ i, ContDiff ℝ ∞ (fun y => e₀ y i))
    (ho : ∀ y i j, (Q 0).g y (e₀ y i) (e₀ y j) = if i = j then 1 else 0) :
    ∃ e, Evolution s Q P.A e₀ e := by
  refine exists_evolution d.lt (fun _ hz => (P.smooth_A ⟨hz,mem_univ _⟩).regular hz)
    (P.plane_smooth he) ?_ hi ho
  intro t ht y v w
  have h : (Q t).g y = P.γ (t,y) := he (t,y) ⟨ht,mem_univ _⟩
  rw [h]
  refine (P.compatible (z := (t,y)) ⟨⟨ht,mem_univ _⟩,mem_univ _⟩ v w).congr ?_ ?_
  · intro r hr
    rw [show (Q r).g y = _ from he (r,y) ⟨hr,mem_univ _⟩]
  rw [h]

theorem plane_kStar {e : ℝ → X → Basis₂} (h : Evolution s Q P.A e₀ e)
    {b : ℝ} (hs : s ≤ 1) (hb : 0 ≤ b) (hn : ∀ z ∈ strip s, P.n z ≤ Λ)
    (hq : Sharp.Q s (size Q P.χ) ≤ ENNReal.ofReal b) (y : X) :
    kStar s Q P.K y ≤ Λ*b :=
  h.kStar_le (P.plane_smooth he).continuousOn (P.plane_raise he) hs hb
    (n := P.n) (fun _ hz => ((P.smooth_n ⟨hz,mem_univ _⟩).regular hz).continuousWithinAt)
    (fun z hz => ⟨P.n_pos ⟨hz,mem_univ _⟩,hn z hz⟩) (fun _ _ => rfl) hq y

end Curvature.Optical.Transported
