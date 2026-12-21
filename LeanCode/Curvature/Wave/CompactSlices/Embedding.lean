import Curvature.Wave.SmoothEvolution.Derivative
import Curvature.Wave.TimeMultipliers
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Compactly supported bounded jets in real Sobolev spaces

For `st:fe020-3:compact-slices`, square-integrable norms on a fixed
compact support are bounded by its volume times the squared supremum.
The map to the real Fourier completion is bounded and linear on the
subspace with this support.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q m : ℕ} {K : Set (Eucl d)}

/-- Construct an element from estimates for the physical derivatives.
This remains valid for a zero target or zero derivative bounds. -/
theorem lift_partials {f : L d q} {b : MultiIndex d → ℝ}
    (h : ∀ α ∈ indices d m, ∃ v : L d q, HasWeakPartial ⊤ α f v ∧ ‖v‖^2 ≤ b α) :
    ∃ u : H d q m, physical m u = f ∧
      ‖u‖^2 ≤ ((d : ℝ)+1)^m * ∑ α ∈ indices d m, b α := by
  classical
  have hw : HasL2Partials m f := fun α ha => ⟨_,(h α ha).choose_spec.1⟩
  obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff m f).mpr hw
  let g (α : MultiIndex d) : L d q := if ha : α ∈ indices d m then (h α ha).choose else 0
  have hg (α) (ha : α ∈ indices d m) :
      HasWeakPartial ⊤ α (physical m u) (g α) ∧ ‖g α‖ ^ 2 ≤ b α := by
    rw [physical, hu, show g α = _ from dif_pos ha]
    exact (h α ha).choose_spec
  refine ⟨u,hu,(Hs.real_integer_norm_bounds (u := u) (g := g)
    (fun α ha => (hg α ha).1)).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α ha => (hg α ha).2) (by positivity)

/-- Uniqueness identifies the classical derivatives of any smooth slice
that is represented by a Sobolev class. -/
theorem partialL_ae {f : Eucl d → Eucl q} {u : H d q m}
    (hf : ContDiff ℝ ∞ f) (he : (physical m u : Eucl d → Eucl q) =ᵐ[volume] f)
    (α : MultiIndex d) (ha : (∑ i, α i) ≤ m) :
    (partialL α ha u : Eucl d → Eucl q) =ᵐ[volume] Mixed.derivs axis α f := by
  have hc : ContDiffOn ℝ m f (⊤ : TopologicalSpace.Opens (Eucl d)) :=
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have hw := (classical_weak hc α ha).1
  rw [Mixed.derivs_axis]
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    ((partialL_weak α ha u).congr (ae_restrict_of_ae he) EventuallyEq.rfl).unique hw

theorem partial_zero_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Eucl d → E} (hK : IsClosed K) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x ∉ K, f x = 0) (α : MultiIndex d) : ∀ x ∉ K, Mixed.derivs axis α f x = 0 := by
  induction α using Mixed.index_induction with
  | base => rwa [Mixed.derivs_zero]
  | step α i ih =>
    intro x hx
    have he : Mixed.derivs axis α f =ᶠ[𝓝 x] fun _ => 0 :=
      (hK.isOpen_compl.eventually_mem hx).mono fun _ hy => ih _ hy
    rw [Mixed.derivs_step _ hf.contDiffOn isOpen_univ _ _ (mem_univ x),
      he.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).fderiv]
    rfl

theorem compact_lift (hK : IsCompact K) {f : Eucl d → Eucl q}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∉ K, f x = 0) {M : MultiIndex d → ℝ}
    (hb : ∀ α ∈ indices d m, ∀ x, ‖Mixed.derivs axis α f x‖ ≤ M α) :
    ∃ u : H d q m, (physical m u : Eucl d → Eucl q) =ᵐ[volume] f ∧
      ‖u‖ ^ 2 ≤ ((d : ℝ)+1)^m * volume.real K * ∑ α ∈ indices d m, M α ^ 2 := by
  have hk : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => by_contra fun h => hx (hz x h))
  have hi : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hk
  have h (α : MultiIndex d) (ha : α ∈ indices d m) :
      ∃ v : L d q, HasWeakPartial ⊤ α (hi.toLp f) v ∧ ‖v‖^2 ≤ volume.real K * M α ^ 2 := by
    let D := Mixed.derivs axis α f
    have hz' := partial_zero_off hK.isClosed hf hz α
    have hc : Continuous D :=
      continuousOn_univ.mp (Mixed.smooth_derivs _ hf.contDiffOn isOpen_univ α).continuousOn
    have hD : HasCompactSupport D := HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by_contra fun h => hx (hz' x h))
    have hL : MemLp D 2 volume := hc.memLp_of_hasCompactSupport hD
    have hsm : ContDiffOn ℝ m f (⊤ : TopologicalSpace.Opens (Eucl d)) :=
      (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
    have hw : HasWeakPartial ⊤ α f D := by
      rw [show D = _ from Mixed.derivs_axis α f]
      exact (classical_weak hsm α (mem_indices.mp ha)).1
    refine ⟨hL.toLp D,hw.congr (ae_restrict_of_ae hi.coeFn_toLp.symm)
      (ae_restrict_of_ae hL.coeFn_toLp.symm),?_⟩
    have he : ‖hL.toLp D‖^2 = ∫ x in K, ‖D x‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [D,hz' x hx])]
      apply integral_congr_ae
      filter_upwards [hL.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [he, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on ((hc.continuousOn.norm.pow 2).integrableOn_compact hK)
      (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb α ha x) _)
  obtain ⟨u,hu,hu'⟩ := lift_partials (b := fun α => volume.real K * M α ^ 2) h
  rw [← Finset.mul_sum, ← mul_assoc] at hu'
  exact ⟨u,hu ▸ hi.coeFn_toLp,hu'⟩

end Curvature.Wave
