import Curvature.Einstein.GraphFlux
import Curvature.Einstein.ExteriorCutoffs.Kappa
import Curvature.Einstein.WeightLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# An integrated upper bound on the cap

In Lemma 27.59 the compact divergence is integrable on the full
slab. Estimate the integral to the graph by the absolute integral on
the slab, then integrate the slice estimates in time.

See `st:fd029-6:flux-estimate`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {e : Domain → ℝ} {p : Domain → Space}

namespace Current
variable (h : Current ℓ b O e p)
include h

theorem upper (hf : ContDiff ℝ 1 f) (ht : ∀ x, f x ∈ Ioo ℓ b)
    {K : Set Space} (hk : IsCompact K)
    (hs : ∀ t ∈ Icc ℓ b, ∀ x ∉ K, e (t,x) = 0 ∧ p (t,x) = 0)
    {s : ℝ → ℝ} (hc : ContinuousOn s (Icc ℓ b))
    (hB : ∀ t ∈ Icc ℓ b, (∫ x, ‖divergence e p (t,x)‖) ≤ s t) :
    (∫ x, flux f e p x) ≤ (∫ x, e (ℓ,x)) + ∫ t in Icc ℓ b, s t := by
  let k := divergence e p
  have hi : Integrable k ((volume.restrict (Icc ℓ b)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact h.compact_divergence hk hs
  obtain ⟨hj,he⟩ := h.graph_flux hf ht hk hs
  rw [← sub_le_iff_le_add',← integral_sub (h.flux_integrable hf ht hk hs)
    (h.initial_integrable hk hs),he]
  refine le_trans (b := ∫ z, ‖k z‖ ∂(volume.restrict (Icc ℓ b)).prod volume) ?_ ?_
  · rw [integral_prod_symm _ hi.norm]
    apply integral_mono hj hi.norm.integral_prod_right
    intro x
    have H := h.divergence_continuous.comp (f := fun t => (t,x))
      (continuous_id.prodMk continuous_const).continuousOn (s := Icc ℓ b)
      (fun t ht => h.mem ht x)
    change primitive ℓ f k x ≤ ∫ t in Icc ℓ b, ‖k (t,x)‖
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.lt.le]
    exact (intervalIntegral.norm_integral_le_integral_norm (ht x).1.le).trans
      (intervalIntegral.integral_mono_interval le_rfl (ht x).1.le (ht x).2.le
        (.of_forall fun _ => norm_nonneg _) (H.norm.intervalIntegrable_of_Icc h.lt.le))
  · rw [integral_prod _ hi.norm]
    apply integral_mono_ae hi.norm.integral_prod_left (hc.integrableOn_compact isCompact_Icc)
    exact (ae_restrict_mem measurableSet_Icc).mono hB

def cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Space → ℝ) (u : Domain → E) (z : Domain) := k z.2 • u z

theorem cutoff {k : Space → ℝ} (hk : ContDiff ℝ 1 k) :
    Current ℓ b O (cut k e) (cut k p) :=
  ⟨h.lt,h.openSet,h.contains,(hk.comp contDiff_snd).contDiffOn.smul h.scalar,
    (hk.comp contDiff_snd).contDiffOn.smul h.vector⟩

theorem cut_divergence {k : Space → ℝ} (hk : ContDiff ℝ 1 k) {z : Domain} (hz : z ∈ O) :
    divergence (cut k e) (cut k p) z = k z.2 * divergence e p z + fderiv ℝ k z.2 (p z) := by
  have hd : HasFDerivAt (fun y : Domain => k y.2)
      ((fderiv ℝ k z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space)) z :=
    (hk.differentiable one_ne_zero z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
  have he := (hd.smul ((h.scalar.contDiffAt (h.openSet.mem_nhds hz)).differentiableAt
    one_ne_zero).hasFDerivAt).fderiv
  have hp := (hd.smul ((h.vector.contDiffAt (h.openSet.mem_nhds hz)).differentiableAt
    one_ne_zero).hasFDerivAt).fderiv
  have ht : time (cut k e) z = k z.2 * time e z := by
    change fderiv ℝ ((fun y : Domain => k y.2) • e) z (1,0) = _
    rw [he]
    simp [time]
  have hs (i : Fin 3) : space (cut k p) i z =
      k z.2 * space p i z + fderiv ℝ k z.2 (p z i • axis i) := by
    change fderiv ℝ ((fun y : Domain => k y.2) • p) z (0,axis i) i = _
    rw [hp,map_smul]
    simp [space,mul_comm]
  simp only [divergence,ht,hs,Finset.sum_add_distrib,← Finset.mul_sum,
    ← map_sum,Sobolev.sum_coord_axis,mul_add,add_assoc]

omit h in
theorem cut_flux (f k : Space → ℝ) (x : Space) :
    flux f (cut k e) (cut k p) x = k x * flux f e p x := by
  simp [flux,cut,mul_sub]

end Current
end Curvature.Einstein.GraphFlux
