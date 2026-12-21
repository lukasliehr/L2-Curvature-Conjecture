import Curvature.Einstein.State.Parameters

/-!
# Constructing iterates on one fixed time interval

Lemma 27.36. The objects iterated here include the common initial
metric, the range condition and the low bound. In particular the
frozen solve in the successor step cannot change the time.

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

structure Initial (hΛ : 1 ≤ Λ) (I₂ : ℝ) (G₀ : Domain → E) (U₀ : Domain → State) : Prop where
  smooth : ContDiff ℝ ∞ G₀
  values : ∀ x, decode (G₀ x) ∈ Filled.C Λ
  smooth_state : ContDiff ℝ ∞ U₀
  mem : AllOrders U₀
  bound : size 2 U₀ ≤ I₂
  spatial : ∀ x j, fderiv ℝ G₀ x (axis j) = Reduction.row j.succ (U₀ x)

structure Iterate (p : Parameters hΛ I₂) (G₀ : Domain → E) where
  G : Field E
  U : Field State
  path : SmoothPath (canonical hΛ) (Filled.outer hΛ) p.T G U
  initial : G 0 = G₀
  range : ∀ t ∈ Icc (-p.T) p.T, ∀ x, decode (G t x) ∈ Filled.K Λ
  bound : ∀ t ∈ Icc (-p.T) p.T, size 2 (U t) ≤ p.H

namespace Initial

variable (d : Initial hΛ I₂ G₀ U₀)

def start (p : Parameters hΛ I₂) (d : Initial hΛ I₂ G₀ U₀) : Iterate p G₀ where
  G _ := G₀
  U _ := stationary U₀
  path := stationary_path hΛ p.positive p.cap d.smooth d.values d.smooth_state d.mem d.spatial
  initial := rfl
  range _ _ := initial_K hΛ d.values
  bound _ _ := by
    refine (stationary_size (d.mem 2)).trans (d.bound.trans ?_)
    rw [p.low]
    nlinarith [p.nonnegative,one_le_initialFactor (Filled.outer hΛ)]

variable (i : Iterate p G₀)

include d in
theorem low {Y : Field State} (hy : Curve (Icc (-p.T) p.T) ⊤ Y) (h₀ : Y 0 = U₀)
    (he : Solves p.T i.G i.U Y) : ∀ t ∈ Icc (-p.T) p.T, size 2 (Y t) ≤ p.H := by
  have hd := one_le_initialFactor (Filled.outer hΛ)
  have hc := zero_le_one.trans (p.rate 2)
  have H := Recurrence.low_bound (u := fun t => size 2 (Y t))
    (w := fun t => size 2 (i.U t)) p.positive.le hd p.nonnegative p.low hc
    p.energy_time (hy.size_continuous 2) (i.path.smooth.size_continuous 2)
  refine fun t ht => (hy.size_le_pathSize isCompact_Icc 2 ht).trans (H ?_ i.bound)
  intro σ hσ s hs
  have hh := p.energy 2 le_rfl i.path hy he i.bound (by omega) σ hσ s hs
  rw [h₀] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left d.bound
    (zero_le_one.trans hd)) _)

include d in
theorem step : ∃ j : Iterate p G₀, j.U 0 = U₀ ∧ Solves p.T i.G i.U j.U := by
  have hg : ∀ x j, fderiv ℝ (i.G 0) x (axis j) = Reduction.row j.succ (U₀ x) :=
    by rw [i.initial]; exact d.spatial
  obtain ⟨Y,hy,hi,he,_,_,hp⟩ := i.path.linear_step d.smooth_state.continuous d.mem hg
  have hb := d.low i hy hi he
  have hC : ∀ x, decode (i.G 0 x) ∈ Filled.C Λ := by rw [i.initial]; exact d.values
  exact ⟨⟨_,Y,hp (fun _ => evolveMetric_outer hΛ hC hy hb p.range_time),
    (evolveMetric_initial _ _).trans i.initial,fun _ => evolveMetric_mem hΛ hC hy hb p.range_time,hb⟩,hi,he⟩

def sequence (d : Initial hΛ I₂ G₀ U₀) (p : Parameters hΛ I₂) : ℕ → Iterate p G₀
  | 0 => d.start p
  | n+1 => (d.step (d.sequence p n)).choose

theorem solve (n : ℕ) :
    (d.sequence p (n+1)).U 0 = U₀ ∧
    Solves p.T (d.sequence p n).G (d.sequence p n).U (d.sequence p (n+1)).U :=
  (d.step (d.sequence p n)).choose_spec

theorem contraction (n : ℕ) :
    let U := fun i => (d.sequence p i).U
    pathSize (Icc (-p.T) p.T) 0 (U (n+2) - U (n+1)) ≤
      pathSize (Icc (-p.T) p.T) 0 (U (n+1) - U n) / 3 := by
  let i := d.sequence p n
  let j := d.sequence p (n+1)
  let k := d.sequence p (n+2)
  have hi := d.solve (p := p) n
  have hj := d.solve (p := p) (n+1)
  exact Recurrence.contraction (pathSize_nonneg p.nonempty _ _)
    (pathSize_nonneg p.nonempty _ _) p.contraction_time
    (p.difference j.path i.path (j.initial.trans i.initial.symm)
      k.path.smooth j.path.smooth (hj.1.trans hi.1.symm) hj.2 hi.2 j.bound i.bound k.bound j.bound)

end Initial
end Curvature.Einstein.Iteration
