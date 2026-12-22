import Curvature.FIO.Cubes.Transfer

/-!
# Strong convergence on removing the cutoff

In `sc:fio:actual-inverse` the bounded-frequency subspace is dense.
Extension from that subspace uses the same norm bound for all scales.
Only large scales enter the convergence result for inverse maps.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.Bounds (D)

variable (d : Data) (σ : Sign)
    (he : ∀ (N : Scale) (f : D), d.extension σ N f.val = d.regularized σ N f)

theorem agree (n : ℕ+) (f : D) (hf : ∀ᵐ ξ ∂volume, (n:ℝ) < ‖ξ‖ → f.val ξ = 0) :
    d.regularized σ n f = d.regularized σ ⊤ f := by
  refine Lp.ext ((d.regularized_ae σ n f).trans (EventuallyEq.trans
    (Eventually.of_forall fun x => ?_) (d.regularized_ae σ ⊤ f).symm))
  rw [d.M_apply,d.M_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with ξ h
  rcases le_or_gt ‖ξ‖ (n:ℝ) with hξ|hξ
  · rw [d.Φ_low σ n x hξ]
  rw [h hξ,mul_zero,mul_zero]

include he

theorem eventual_agreement (f : D) :
    ∀ᶠ n : ℕ+ in atTop, d.extension σ n f.val = d.extension σ ⊤ f.val := by
  obtain ⟨R,_,hR⟩ := f.property
  filter_upwards [Cubes.scale_tendsto.eventually (eventually_ge_atTop R)] with n hn
  rw [he,he]
  exact d.agree σ n f (hR.mono fun _ h hξ => h (lt_of_le_of_lt hn hξ))

theorem strong {C : ℝ} (hc : 0 < C) (hC : ∀ N, ‖d.extension σ N‖ ≤ C) (f : Scalar) :
    Tendsto (fun n : ℕ+ => d.extension σ n f) atTop (𝓝 (d.extension σ ⊤ f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp
    (Cubes.domain_dense f) (ε/(2*C)) (by positivity)
  have ht (N : Scale) :
      dist (d.extension σ N f) (d.extension σ N g.val) ≤ C * dist f g.val := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((d.extension σ N).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  filter_upwards [d.eventual_agreement σ he g] with n hn
  refine (dist_triangle _ (d.extension σ n g.val) _).trans_lt ?_
  have h := ht n
  rw [hn] at h ⊢
  rw [dist_comm (d.extension σ ⊤ g.val)]
  change dist f g.val < _ at hg
  linarith only [h,ht ⊤,(lt_div_iff₀ (by positivity : 0 < 2*C)).mp hg]

end Curvature.FIO.Branch.Data

namespace Curvature.FIO.Removal

theorem inverse_limit (T : ℕ+ → Scalar →L[ℂ] Scalar)
    (hl : ∀ᶠ n in atTop, ∀ f, 1/2 * ‖f‖ ≤ ‖T n f‖)
    {x y : Scalar} (ht : Tendsto (fun n => T n x) atTop (𝓝 y))
    {f : ℕ+ → Scalar} (he : ∀ᶠ n in atTop, T n (f n) = y) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := ((ht.sub (tendsto_const_nhds (x := y))).norm.const_mul 2)
  simp only [sub_self,norm_zero,mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hl,he] with n hn hn'
  have hb := hn (x - f n)
  rw [map_sub,hn',norm_sub_rev] at hb
  linarith only [hb]

end Curvature.FIO.Removal
