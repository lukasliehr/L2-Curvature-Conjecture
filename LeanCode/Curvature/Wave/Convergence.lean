import Curvature.Wave.Convergence.Limit
import Curvature.Wave.SupportIndependent

/-!
# Removing the frequency projection

The convergence step of `st:a3-linear-wave:euclidean`. One sequence of
solutions at all orders converges uniformly with its derivatives on
the closed time interval. The limits commute with Sobolev inclusion.
The prescribed energy estimate passes to the limit at its original
order with the same constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Wave.System.Bounded

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} (h : S.Bounded T lam Λ)
    {u₀ : ∀ m : ℕ, H d q m} {f : ∀ m : ℕ, ℝ → H d q m}

theorem convergence_energy : Convergence.Energy h :=
  fun P m hm _ _ _ hu hv hf hd he => h.support_bound P m hm hu hv hf hd he

theorem uniform_limits (A : Convergence.Sequence h u₀ f) (m : ℕ) :
    TendstoUniformlyOn (fun N => A.error N m) 0 atTop (Icc 0 T) ∧
    UniformCauchySeqOn (fun N => A.u N m) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N => A.u N m) (A.field h.convergence_energy m) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N => A.v N m) (A.velocity h.convergence_energy m) atTop (Icc 0 T) :=
  ⟨A.error_tendsto h.convergence_energy m,A.cauchy h.convergence_energy m,
    A.field_tendsto h.convergence_energy m,A.velocity_tendsto h.convergence_energy m⟩

theorem limit_sup (A : Convergence.Sequence h u₀ f) {m : ℕ} (hm : 1 ≤ m) :
    sSup ((fun t => ‖A.field h.convergence_energy m t‖) '' Icc 0 T) ≤
      SupportBound.energyConstant d m T lam Λ (S.M T m) *
        (‖u₀ m‖ + ∫ r in (0:ℝ)..T, ‖f m r‖) := by
  refine csSup_le ((nonempty_Icc.mpr h.time.le).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact A.field_bound h.convergence_energy hm ht

theorem convergence (h₀ : Compatible u₀)
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hfc : ∀ t ∈ Icc 0 T, Compatible (fun m => f m t)) :
    ∃ U V : ∀ m : ℕ, ℝ → H d q m,
      (∀ m, U m 0 = u₀ m) ∧
      (∀ m, ContinuousOn (U m) (Icc 0 T)) ∧ (∀ m, ContinuousOn (V m) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Compatible (fun m => U m t)) ∧
      (∀ t ∈ Icc 0 T, Compatible (fun m => V m t)) ∧
      (∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (U m) (V m t) (Icc 0 T) t ∧
        h.solves none m t (U (m+1) t) (V m t) (f m t)) ∧
      ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 T, ‖U s t‖ ≤
        SupportBound.energyConstant d s T lam Λ (S.M T s) *
          (‖u₀ s‖ + ∫ r in (0:ℝ)..T, ‖f s r‖) := by
  obtain ⟨A⟩ := Convergence.Sequence.nonempty h h₀ hf hfc
  have hb := h.convergence_energy
  exact ⟨A.field hb,A.velocity hb,A.field_initial hb,
    fun m => (A.field_derivative hb m).1.continuousOn,
    fun m => (A.velocity_tendsto hb m).continuousOn
      (Eventually.of_forall fun N => A.continuous N m).frequently,
    fun _ ht => A.field_compatible hb ht,fun _ ht => A.velocity_compatible hb ht,
    fun m t ht => ⟨(A.field_derivative hb m).2 t ht,A.field_solves hb m ht⟩,
    fun _ hs _ ht => A.field_bound hb hs ht⟩

end Curvature.Wave.System.Bounded
