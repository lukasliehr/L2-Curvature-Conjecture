import Curvature.Calculus.LapseEnergy
import Curvature.Green.LogLapse.Energy.Data

/-!
# Slice energy estimate for the lapse

Lemma `st:fd039-1:lapse-energy`. The smooth truncations of `1 - n` have compact support and energy
at most the integral of `n|k|²(1-n)`. No Sobolev inequality is needed. The differentials of the
truncations converge to `dn` at every point, and Fatou gives the bound for `dn`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Green.LapseEnergy
open Green.LogLapse (K continuous_K)
open Harmonic (X volumeMeasure laplacian)
open Hilbert.ManifoldEnergy (d frame)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n V : M → ℝ}

/-- The energy of a normalized lapse is at most the mass of the potential. -/
theorem energy_le (H : Data hg n V) : eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) ≤
    ENNReal.ofReal (√(eLpNorm V 1 (volumeMeasure hg)).toReal) := by
  have hm (j : ℕ) : AEStronglyMeasurable (hg.differentialNorm (H.seq j).val) (volumeMeasure hg) :=
    (test_mem hg (H.seq j)).1
  have ht (x : M) : Tendsto (fun j => hg.differentialNorm (H.seq j).val x) atTop
      (𝓝 (hg.differentialNorm n x)) := by
    refine tendsto_const_nhds.congr' ((H.derivative_limit x).mono fun j hj => ?_)
    have h₀ : hg.differentialNorm n x = hg.differentialNorm (w n) x :=
      (congrFun (complement_length hg H.smooth) x).symm
    change hg.differentialNorm n x = hg.differentialNorm (H.seq j).val x
    rw [h₀,← norm_d hg (frame hg) (w n) x,← norm_d hg (frame hg) (H.seq j).val x]
    exact (congrArg norm hj).symm
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun j => H.test_uniform (scale_pos j)) hm
    (.of_forall ht)

/-- **Lemma** `st:fd039-1:lapse-energy`, on every boundaryless three-dimensional manifold. The
equation is `Δn = n|k|²` with the divergence of the gradient, which is the trace of the Hessian by
`Green.trace_hessian`. -/
theorem lapse_energy {k : Tensor.Field X M 0 2} (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (h₂ : eLpNorm (fun x => hg.tensorNorm (k x)) 2 (volumeMeasure hg) < ⊤)
    (hn : ContMDiff I R ∞ n) (hr : ∀ x, n x ∈ Ioc (0:ℝ) 1)
    (hl : Tendsto n (cocompact M) (𝓝 1))
    (he : ∀ x, laplacian hg n x = n x * hg.tensorNorm (k x) ^ 2) :
    eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) ≤
      eLpNorm (fun x => hg.tensorNorm (k x)) 2 (volumeMeasure hg) := by
  have hm : MemLp (fun x => hg.tensorNorm (k x)) 2 (volumeMeasure hg) :=
    ⟨(continuous_K hg hk).aestronglyMeasurable,h₂⟩
  have H : Data hg n fun x => hg.tensorNorm (k x) ^ 2 :=
    ⟨hn,hm.integrable_sq,fun _ => sq_nonneg _,fun x => (he x).trans (mul_comm _ _),
      fun x => ⟨(hr x).1.le,(hr x).2⟩,(levels hl).2.2⟩
  refine (energy_le hg H).trans_eq ?_
  have h := Sequence.extended_norm_square (volumeMeasure hg) 1 fun x => hg.tensorNorm (k x)
  rw [mul_one] at h
  rw [h,ENNReal.toReal_pow,Real.sqrt_sq ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h₂.ne]

end Curvature.Strategy.NormalGraph
