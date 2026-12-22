import Curvature.Optical.ParallelFrame.RaySup.Bundle

/-!
# Ray supremum estimates on a coordinate plane

Lemma 72.2 (`st:fm096-1:ray-sup`). The time interval is closed.
By `maximum_eq` and `xt_eq` each mixed norm is the spatial norm of
the pointwise time supremum. The connection is measured using the
fibre metric throughout, with one inverse section metric for the
spatial derivative. The first two inequalities extend to infinite
norms.
-/

open Filter MeasureTheory Module Set Bundle FiberBundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

variable {s A : ℝ} {V : Base → Type*} [∀ z, NormedAddCommGroup (V z)]
    [∀ z, InnerProductSpace ℝ (V z)] {F : ∀ z, V z} {D : Derivative V}

/-- The two comparison-free inequalities, followed by the estimate
using only the upper bound for the spatial slot. -/
structure Bounds (s : ℝ) (F : ∀ z, V z) (D : Derivative V) : Prop where
  two : xt s 2 ⊤ (length F) ≤ eLpNorm (initial (length F)) 2 volume +
    (ENNReal.ofReal s)^(1/2:ℝ) * eLpNorm (temporal D) 2 (slab s)
  squared : xt s 2 ⊤ (length F)^2 ≤ eLpNorm (initial (length F)) 2 volume ^ 2 +
    2 * eLpNorm (temporal D) 2 (slab s) * eLpNorm (length F) 2 (slab s)
  four : ∀ A : ℝ, 1 ≤ A → ∀ m : Metric s, (∀ z ∈ strip s, ∀ v, m.γ z v v ≤ A * ‖v‖^2) →
    eLpNorm (initial (length F)) 4 volume < ⊤ →
    eLpNorm (length F) 2 (slab s) < ⊤ →
    eLpNorm (temporal D) 2 (slab s) < ⊤ →
    eLpNorm (spatial m D) 2 (slab s) < ⊤ →
    xt s 4 ⊤ (length F) ≤ ENNReal.ofReal (cost A) *
      (eLpNorm (initial (length F)) 4 volume +
        eLpNorm (temporal D) 2 (slab s)^(1/2:ℝ) * eLpNorm (spatial m D) 2 (slab s)^(1/2:ℝ))

theorem Pairing.bounds (d : Pairing s F D) (hs : 0 < s) : Bounds s F D :=
  ⟨(d.control_time hs).two,(d.control_time hs).two_squared,
    fun _ hA m h => (d.control hs m hA h).four⟩

local notation "I" => 𝓘(ℝ,Base)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    [ContMDiffVectorBundle ∞ W V I] [IsContMDiffRiemannianBundle I ∞ W V]

theorem ray_sup (hs : s ∈ Ioc 0 1) (h : SmoothSection s W F D) : Bounds s F D :=
  (h.pairing hs.1).bounds hs.1

theorem global (hs : s ∈ Ioc 0 1) (C : CovariantDerivative I W V)
    (hc : Current.SmoothConnection C) (hm : C.IsMetricCompatible)
    (hf : ContMDiff I ((I).prod 𝓘(ℝ,W)) ∞ (T% F)) :
    Bounds s F (fun z => C F z) :=
  ray_sup hs (smoothSection_of_global C hc hm hf s)

end Curvature.Optical.RaySup
