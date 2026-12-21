import Curvature.Einstein.State.Step
import Curvature.Einstein.State.Recurrence.Higher

/-!
# Uniform estimates at all orders along a single iteration

Lemma 27.36. The stationary iterate is allowed to have a different
initial velocity. The first contraction compares two solved iterates
with identical initial data. All estimates use the same low time.

See `st:fd029-3:iteration-bounds`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {Λ I₂ : ℝ} {hΛ : 1 ≤ Λ} {p : Parameters hΛ I₂}
    {G₀ : Domain → E} {U₀ : Domain → State}

namespace Initial

variable (d : Initial hΛ I₂ G₀ U₀)

theorem high (p : Parameters hΛ I₂) (r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    pathSize (Icc (-p.T) p.T) r (d.sequence p n).U ≤ p.high r * size r U₀ := by
  let a := initialFactor (Filled.outer hΛ) * size r U₀
  let u := fun n t => size r ((d.sequence p n).U t)
  have hc : ∀ n, ContinuousOn (u n) (Icc (-p.T) p.T) :=
    fun n => (d.sequence p n).path.smooth.size_continuous r
  have hd := one_le_initialFactor (Filled.outer hΛ)
  have ha := mul_nonneg (zero_le_one.trans hd) (size_nonneg r U₀)
  have h₀ (s) (_ : s ∈ Icc (-p.T) p.T) : u 0 s ≤ a :=
    (stationary_size (d.mem r)).trans (le_mul_of_one_le_left (size_nonneg _ _) hd)
  have he (m : ℕ) (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
      u (m+1) (σ*t) ≤ a + p.a r * ∫ v in (0:ℝ)..t, u (m+1) (σ*v) + u m (σ*v) := by
    have H := p.energy r hr (d.sequence p m).path (d.sequence p (m+1)).path.smooth
      (d.solve m).2 (d.sequence p m).bound (fun _ => (d.sequence p (m+1)).bound) σ hσ t ht
    rw [(d.solve m).1] at H
    exact H
  refine pathSize_le p.nonempty fun t ht => ?_
  refine (Recurrence.higher ha (zero_le_one.trans (p.rate r)) hc h₀ he n t ht).trans_eq ?_
  unfold Parameters.high
  ring

theorem low_size (p : Parameters hΛ I₂) (n : ℕ) :
    pathSize (Icc (-p.T) p.T) 2 (d.sequence p n).U ≤ p.H :=
  pathSize_le p.nonempty (d.sequence p n).bound

theorem converges_geometrically (p : Parameters hΛ I₂) :
    ∀ n, pathSize (Icc (-p.T) p.T) 0 ((d.sequence p (n+2)).U - (d.sequence p (n+1)).U) ≤
      pathSize (Icc (-p.T) p.T) 0 ((d.sequence p (n+1)).U - (d.sequence p n).U) / 3 :=
  fun n => d.contraction n

end Initial

/-- All numerical constants are selected before either initial field. -/
theorem iteration_bounds (hΛ : 1 ≤ Λ) (hI : 0 ≤ I₂) :
    ∃ (T H : ℝ) (D : ℕ → ℝ), 0 < T ∧ T ≤ 1 ∧ 1 ≤ H ∧ (∀ r, 1 ≤ D r) ∧
    ∀ (G₀ v₀ : Domain → E), ContDiff ℝ ∞ G₀ → ContDiff ℝ ∞ v₀ →
    (∀ x, decode (G₀ x) ∈ Filled.C Λ) →
    let U₀ := initialState G₀ v₀
    AllOrders U₀ → size 2 U₀ ≤ I₂ →
    ∃ (G : ℕ → Field E) (U : ℕ → Field State),
      (∀ n, SmoothPath (canonical hΛ) (Filled.outer hΛ) T (G n) (U n)) ∧
      (∀ n, G n 0 = G₀) ∧
      (∀ n t, t ∈ Icc (-T) T → ∀ x, decode (G n t x) ∈ Filled.K Λ) ∧
      G 0 = (fun _ => G₀) ∧ U 0 = (fun _ => stationary U₀) ∧
      (∀ n, U (n+1) 0 = U₀ ∧ Solves T (G n) (U n) (U (n+1))) ∧
      (∀ n, pathSize (Icc (-T) T) 2 (U n) ≤ H) ∧
      (∀ r, 2 ≤ r → ∀ n, pathSize (Icc (-T) T) r (U n) ≤ D r * size r U₀) ∧
      ∀ n, pathSize (Icc (-T) T) 0 (U (n+2)-U (n+1)) ≤
        pathSize (Icc (-T) T) 0 (U (n+1)-U n) / 3 := by
  obtain ⟨p⟩ := parameters hΛ hI
  refine ⟨p.T,p.H,p.high,p.positive,p.cap,p.bound,p.one_le_high,?_⟩
  intro G₀ v₀ hg hv hc U₀ hm hb
  let d : Initial hΛ I₂ G₀ U₀ :=
    ⟨hg,hc,initialState_smooth hg hv,hm,hb,fun x j => (initialState_space _ _ x j).symm⟩
  exact ⟨fun n => (d.sequence p n).G,fun n => (d.sequence p n).U,
    fun n => (d.sequence p n).path,fun n => (d.sequence p n).initial,
    fun n => (d.sequence p n).range,rfl,rfl,fun _ => d.solve _,d.low_size p,d.high p,
    d.converges_geometrically p⟩

end Curvature.Einstein.Iteration
