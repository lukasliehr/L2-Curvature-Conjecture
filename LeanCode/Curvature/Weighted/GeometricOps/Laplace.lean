import Curvature.Weighted.GeometricOps.Basic

/-!
# Local square integrability and the smooth Laplacian

Every coefficient is bounded on each compact subset. In the C² case
the weak formula agrees almost everywhere with the divergence expression
used for harmonic coordinates.

See `st:weighted-elliptic-a:geometric-ops`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Geometric
open RicciCoordinates (Mat density Γ part)

variable {Ω : Region} {g : X → Mat 3} {u v : X → ℝ} {K : Set X}

theorem bounded_on_compact {f : X → ℝ} (hf : ContinuousOn f Ω)
    (hk : K ⊆ (Ω : Set X)) (hc : IsCompact K) : MemLp f ⊤ (volume.restrict K) := by
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuousOn (hf.mono hk)
  exact memLp_top_of_bound ((hf.mono hk).aestronglyMeasurable hc.measurableSet) C
    ((ae_restrict_mem hc.measurableSet).mono fun _ hx => h _ hx)

theorem Metric.laplace_local (hg : Metric Ω g) (hu : LocalSobolev Ω 2 u) :
    LocalL2 Ω (laplace Ω g u) := by
  intro K hk hc
  have hd := (hu.of_le (by decide : 1 ≤ 2)).gradient_local K hk hc
  have hh := hu.hessian_local K hk hc
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  have hΓ : MemLp (fun x => ∑ k, Γ g k i j x * gradient Ω u x k) 2 (volume.restrict K) :=
    memLp_finsetSum _ fun k _ => (hd.eval_piLp k).mul'
      (bounded_on_compact (hg.one.gamma_continuous k i j) hk hc)
  exact (((hh.eval_piLp i).eval_piLp j).sub hΓ).mul'
    (bounded_on_compact (hg.inverse_continuous i j) hk hc)

theorem gradient_congr (hu : LocalSobolev Ω 1 u) (he : u =ᵐ[vol Ω] v) :
    gradient Ω u =ᵐ[vol Ω] gradient Ω v := by
  have h (i : Fin 3) := hu.derivative_congr he
    (⟨Mixed.unitIndex i,mem_indices.mpr (by simp)⟩ : JetIndex 1)
  filter_upwards [ae_all_iff.mpr h] with x hx using PiLp.ext hx

theorem laplace_congr (g : X → Mat 3) (hu : LocalSobolev Ω 2 u) (he : u =ᵐ[vol Ω] v) :
    laplace Ω g u =ᵐ[vol Ω] laplace Ω g v := by
  have h (i j : Fin 3) := hu.derivative_congr he
    (⟨Mixed.unitIndex i + Mixed.unitIndex j,mem_indices.mpr (by simp)⟩ : JetIndex 2)
  have hh : hessian Ω u =ᵐ[vol Ω] hessian Ω v := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx using
      PiLp.ext fun i => PiLp.ext (hx i)
  filter_upwards [hh,gradient_congr (hu.of_le (by decide : 1 ≤ 2)) he] with x hx hd
  rw [laplace,laplace,hx,hd]

theorem Metric.laplace_formula (hg : Metric Ω g) (u : X → ℝ) {x : X} (hx : x ∈ Ω) :
    laplace Ω g u x = (∑ i, ∑ j, (g x)⁻¹ i j * hessian Ω u x i j) -
      ∑ k, RicciCoordinates.raisedGauge g k x * gradient Ω u x k := by
  simp only [laplace,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg (_ - ·) ?_
  trans ∑ i, ∑ k, ∑ j, (g x)⁻¹ i j * (Γ g k i j x * gradient Ω u x k)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hg.one.contraction hx]
  simp only [Finset.sum_mul,mul_assoc]

theorem Metric.laplace_classical (hg : Metric Ω g) (hu : ContDiffOn ℝ 2 u Ω) :
    laplace Ω g u =ᵐ[vol Ω] RicciCoordinates.laplace g u := by
  have hu' : ContDiffOn ℝ (↑(2:ℕ) : ℕ∞ω) u Ω := by simpa using hu
  have hs := classical_localSobolev hu'
  have he (i) : (fun x => gradient Ω u x i) =ᵐ[vol Ω] part i u :=
    ((hs.of_le (by decide : 1 ≤ 2)).first_weak i).unique
      (Sobolev.directional_weak hu' (vs := [Sobolev.axis i]) (by simp))
  have hh (i j) : (fun x => hessian Ω u x i j) =ᵐ[vol Ω] part i (part j u) :=
    (hs.weak_hessian i j).unique
      (Sobolev.directional_weak hu' (vs := [Sobolev.axis i,Sobolev.axis j]) le_rfl)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ae_all_iff.mpr he,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx hd ht
  rw [hg.laplace_formula u hx,hg.one.laplace_formula hx hu]
  simp only [hd,ht]

end Curvature.Weighted.Geometric
