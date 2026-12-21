import Curvature.Weighted.Elliptic.Critical.Outer.Basic
import Curvature.Weighted.Euclidean
import Curvature.Calculus.ContinuityBackground

/-!
# Exhaustion after a single outer truncation

For Theorem 16.25(3) use the ordered norm on each ball. Both
orders of a mixed second derivative are retained, and the bound
passes to the full extended norm before finiteness is known.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Weighted.Elliptic.Critical
open Sobolev (radialQuotient)
open Mixed (unitIndex)
variable {L R : ℝ} {z : X → ℝ}

theorem truncate_jets (hL : 0 < L) (hz : LocalSobolev ⊤ 2 z) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0:X) L),
      truncate z L x = z x ∧ gradient ⊤ (truncate z L) x = gradient ⊤ z x ∧
        hessian ⊤ (truncate z L) x = hessian ⊤ z x := by
  let Ω : Region := ⟨Metric.ball (0:X) L,Metric.isOpen_ball⟩
  have he : truncate z L =ᵐ[vol Ω] z :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => truncate_eq z hL hx
  have hv := (truncate_mem hL hz).1
  have hd (α : Index) (hα : degree α ≤ 2) :
      derivative ⊤ α (truncate z L) =ᵐ[vol Ω] derivative ⊤ α z :=
    (Sobolev.HasWeakDeriv.restrict (hv.partial hα) (le_top : Ω ≤ ⊤)).eq_of_source
      (Sobolev.HasWeakDeriv.restrict (hz.partial hα) le_top) he
  filter_upwards [he,ae_all_iff.mpr fun i => hd (unitIndex i) (by simp),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hd (unitIndex i + unitIndex j) (by simp)]
      with x hx h₁ h₂
  exact ⟨hx,PiLp.ext h₁,PiLp.ext fun i => PiLp.ext (h₂ i)⟩

theorem truncate_laplace (hL : 0 < L) (hr : 2*R < L) (hz : LocalSobolev ⊤ 2 z) :
    eLpNorm (weight • Euclidean.laplace (truncate z L)) 2
        (volume.restrict (Metric.closedBall (0:X) (2*R))) =
      eLpNorm (fun x => weight x * Euclidean.laplace z x) 2
        (volume.restrict (Metric.closedBall (0:X) (2*R))) := by
  apply eLpNorm_congr_ae
  filter_upwards [(truncate_jets hL hz).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (Metric.closedBall_subset_ball hr)))] with x hx
  simp only [Euclidean.laplace,Curvature.Elliptic.laplacian,Pi.smul_apply',smul_eq_mul,hx.2.2]

theorem restricted_two {E : Type*} [NormedAddCommGroup E] (f : X → E)
    {D : ℕ → Set X} (hm : Monotone D) (he : ⋃ n, D n = univ) :
    Tendsto (fun n => eLpNorm f 2 (volume.restrict (D n)) ^ 2)
      atTop (𝓝 (eLpNorm f 2 volume ^ 2)) := by
  have hh (μ : Measure X) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  have ht := (ContinuityBackground.increasing_domains volume hm (fun x => ‖f x‖ₑ ^ 2)).2
  rw [he,setLIntegral_univ] at ht
  simp_rw [hh]
  exact ht

theorem exhaust (hr : 0 < R) (hz : LocalSobolev ⊤ 2 z) {B : ℝ≥0∞}
    (hb : ∀ L : ℝ, 4*R < L → ellipticNorm 2 (-1/2) (truncate z L) ≤ B) :
    ellipticNorm 2 (-1/2) z ≤ B := by
  let r (n : ℕ) := 4*R + n + 1
  let D (n : ℕ) := Metric.ball (0:X) (r n)
  have hm : Monotone D := fun _ _ h => Metric.ball_subset_ball
    (add_le_add_left (add_le_add_right (Nat.cast_le.mpr h) _) _)
  have he : ⋃ n, D n = univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n,?_⟩
    change x ∈ Metric.ball (0:X) (4*R+n+1)
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  apply le_of_sq_eNorm
  rw [central_sq]
  have ht := ((restricted_two (radialQuotient z) hm he).add
    (restricted_two (gradient ⊤ z) hm he)).add (restricted_two (weight • hessian ⊤ z) hm he)
  refine le_of_tendsto ht (.of_forall fun n => ?_)
  have hr' : 4*R < r n := by unfold r; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hj := truncate_jets (show 0 < r n by linarith) hz
  have hl := pow_le_pow_left₀ zero_le (hb _ hr') 2
  rw [central_sq] at hl
  have h₀ : radialQuotient z =ᵐ[volume.restrict (D n)] radialQuotient (truncate z (r n)) :=
    hj.mono fun _ hx => by simp only [radialQuotient,hx.1]
  have h₁ : gradient ⊤ z =ᵐ[volume.restrict (D n)] gradient ⊤ (truncate z (r n)) :=
    hj.mono fun _ hx => hx.2.1.symm
  have h₂ : weight • hessian ⊤ z =ᵐ[volume.restrict (D n)] weight • hessian ⊤ (truncate z (r n)) :=
    hj.mono fun _ hx => by rw [Pi.smul_apply',Pi.smul_apply',hx.2.2]
  rw [eLpNorm_congr_ae h₀,eLpNorm_congr_ae h₁,eLpNorm_congr_ae h₂]
  refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) hl
  all_goals exact pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ Measure.restrict_le_self) _

end Curvature.Weighted.Elliptic.Critical
