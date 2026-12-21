import Curvature.Heat.Bands.Symbols

/-!
# Strong summation of the spectral bands

The resolvent can be used to approximate the input before choosing
the number of bands. The estimate holds on the full directed set of
finite subsets, so it also yields convergence of the initial sums.
-/

open Filter Set
open scoped Topology Real
noncomputable section

namespace Curvature.Heat.Bands

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] (op : Symbol →ₐ[ℝ] (H →L[𝕜] H))
    (hn : ∀ g, ‖op g‖ ≤ ‖g‖) (hd : DenseRange (op coord))

include hn in
theorem error_estimate (x y : H) (g : Symbol) {D δ : ℝ} (hD : ‖1-g‖ ≤ D)
    (hδ : ‖(1-g)*coord‖ ≤ δ) :
    dist (op g x) x ≤ D * ‖x - op coord y‖ + δ * ‖y‖ := by
  let T := op (1-g)
  have he : x - op g x = T (x - op coord y) + op ((1-g)*coord) y := by
    rw [map_mul,map_sub T]
    change _ = _ + T (op coord y)
    rw [sub_add_cancel]
    simp [T]
  rw [dist_comm,dist_eq_norm,he]
  exact (norm_add_le _ _).trans (add_le_add (T.le_of_opNorm_le ((hn _).trans hD) _)
    ((op _).le_of_opNorm_le ((hn _).trans hδ) _))

include hn hd in
theorem resolution (g : ℕ → Symbol) {D : ℝ} (hD : 0 < D)
    (hb : ∀ s : Finset ℕ, ‖(1:Symbol) - ∑ j ∈ s, g j‖ ≤ D)
    {δ : ℕ → ℝ} (he : ∀ J : ℕ, ∀ s : Finset ℕ, Finset.range (J+1) ⊆ s →
      ‖((1:Symbol) - ∑ j ∈ s, g j) * coord‖ ≤ δ J)
    (hδ : Tendsto δ atTop (𝓝 0)) (x : H) :
    HasSum (fun j => op (g j) x) x := by
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, op (g j) x) atTop (𝓝 x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' := half_pos hε
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hd x) (ε/2 / D) (by positivity)
  have h₁ : D * ‖x - op coord y‖ < ε/2 := by
    rw [dist_eq_norm,lt_div_iff₀ hD,mul_comm] at hy
    exact hy
  have ht := hδ.mul_const ‖y‖
  rw [zero_mul] at ht
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds hε')).exists
  filter_upwards [eventually_ge_atTop (Finset.range (J+1))] with s hs
  have hu := error_estimate op hn x y _ (hb s) (he J s hs)
  rw [map_sum,sum_apply] at hu
  exact hu.trans_lt ((add_lt_add h₁ hJ).trans_eq (add_halves ε))

namespace Cutoff
variable (C : Cutoff)

include hn hd in
theorem band_hasSum (x : H) : HasSum (fun j => C.project op j x) x := by
  refine resolution op hn hd C.band zero_lt_one C.norm_residual
    (δ := fun J => (1+(4:ℝ)^J)⁻¹) (fun _ _ h => C.resolvent_error h) ?_ x
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)))

include hn hd in
theorem partial_tendsto (x : H) :
    Tendsto (fun J => C.partialSum op J x) atTop (𝓝 x) := by
  have ht := (C.band_hasSum op hn hd x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,partialSum,sum_apply] using ht

end Cutoff
end Curvature.Heat.Bands
