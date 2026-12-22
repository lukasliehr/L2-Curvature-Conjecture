import Curvature.Sobolev.VectorDistribution.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Smooth density for the local testing argument

Approximate in L¹ on growing compact balls. The resulting single
sequence converges on every compact restriction. This applies to
the unweighted chart without a global bound on the frame.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W]

theorem smooth_dense {d : ℕ} :
    Dense {u : L1Loc d ℂ W | ∃ f : Domain d → W, ∃ hf : ContDiff ℝ ∞ f,
      u = L1Loc.ofFunction ℂ hf.continuous.locallyIntegrable} := by
  intro u
  let K (n : ℕ) : CompactSet d := ⟨closedBall 0 n, isCompact_closedBall _ _⟩
  have he (n : ℕ) := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
    (u.restrict_mem (K n)) (show (0:ℝ) < 1 / (n+1:ℝ) by positivity)
  choose f _ hf hn using he
  let v (n : ℕ) : L1Loc d ℂ W := L1Loc.ofFunction ℂ (hf n).continuous.locallyIntegrable
  refine mem_closure_of_tendsto (f := v) (b := atTop) ?_ (.of_forall fun n => ⟨_,hf n,rfl⟩)
  apply L1Loc.tendsto_iff.mpr
  intro A
  obtain ⟨R,_,hR⟩ := A.property.isBounded.subset_closedBall_lt 0 0
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n h
  have ha : A.val ⊆ (K n).val := hR.trans (closedBall_subset_closedBall h)
  rw [← L1Loc.restrict_norm, L1Loc.restrictions, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_def, eLpNorm_congr_ae (L1Loc.restrict_mem (v n-u) A).coeFn_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hv : (v n-u).repr =ᵐ[volume] (f n - u.repr) :=
    (L1Loc.repr_sub _ _).trans ((L1Loc.repr_ofFunction ℂ _).sub EventuallyEq.rfl)
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hv), eLpNorm_sub_comm]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono ha le_rfl)).trans (hn n)

end Curvature.Optical.Massive.Hessian
