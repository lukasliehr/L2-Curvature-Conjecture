import Curvature.Elliptic.DifferenceQuotient.Smooth
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Strong local convergence of the Hessians

Part 3, Lemma 11.30, Step 3. Convergence of the smooth gradients and
the divergences of their fluxes on a compact support controls the
Cauchy criterion on the interior plateau. The resulting limit is
identified by weak tests and carries the same constant.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K : Set (Domain d)} {η : Domain d → ℝ}
    {q : Domain d → Coefficient d} {a b L M : ℝ}

section Difference
variable {u v : Domain d → ℝ}

theorem coord_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Fin d) :
    coord j (u-v) = coord j u - coord j v := by
  funext x
  rw [coord, fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

theorem gradient_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    gradient (u-v) = gradient u - gradient v := by
  funext x
  exact PiLp.ext fun i ↦ congrFun (coord_sub hu hv i) x

theorem hessian_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    hessian (u-v) = hessian u - hessian v := by
  funext x
  apply PiLp.ext
  intro i
  change gradient (coord i (u-v)) x = _
  rw [coord_sub hu hv, gradient_sub (coord_smooth hu i) (coord_smooth hv i)]
  rfl

theorem div_flux_sub (hq : ContDiffOn ℝ ∞ q Ω)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    EqOn (divergence (flux q (u-v))) (divergence (flux q u) - divergence (flux q v)) Ω := by
  have he : flux q (u-v) = flux q u - flux q v := by
    funext x
    simp only [flux, gradient_sub hu hv, Pi.sub_apply, map_sub]
  rw [he]
  intro x hx
  have hn := Ω.isOpen.mem_nhds hx
  have h₁ := ((flux_smooth hq hu).contDiffAt hn).differentiableAt (by simp)
  have h₂ := ((flux_smooth hq hv).contDiffAt hn).differentiableAt (by simp)
  rw [Pi.sub_apply, divergence, divergence, divergence, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coord, fderiv_sub h₁ h₂]; rfl

end Difference

section Limits
variable {E : Type*} [NormedAddCommGroup E] {μ : Measure (Domain d)}
    {u : ℕ → Domain d → E} {f : Domain d → E}

theorem size_tendsto (hu : ∀ n, MemLp (u n) 2 μ) (hf : MemLp f 2 μ)
    (he : Tendsto (fun n ↦ eLpNorm (u n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ size (u n) μ) atTop (𝓝 (size f μ)) := by
  simpa only [Lp.norm_toLp, size] using
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).mpr he).norm

theorem size_diff_tendsto (hu : ∀ n, MemLp (u n) 2 μ) (hf : MemLp f 2 μ)
    (he : Tendsto (fun n ↦ eLpNorm (u n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ ↦ size (u p.1 - u p.2) μ) atTop (𝓝 0) := by
  have hc := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).mpr he).cauchySeq
  refine (cauchySeq_iff_tendsto_dist_atTop_0.mp hc).congr ?_
  intro p
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

theorem entry_tendsto {A : ℕ → Domain d → Gradient d E} {G : Domain d → Gradient d E}
    (h : Tendsto (fun n ↦ eLpNorm (A n-G) 2 μ) atTop (𝓝 0)) (i : Fin d) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ A n x i) - fun x ↦ G x i) 2 μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_mono fun x ↦ PiLp.norm_apply_le ((A n-G) x) i

end Limits


variable {v : ℕ → Domain d → ℝ} {G : Domain d → Domain d} {f : Domain d → ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hη : ContDiff ℝ ∞ η) (hb : Bounds q η K a b L M)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hg : MemLp G 2 (volume.restrict K)) (hf : MemLp f 2 (volume.restrict K))
    (hd : Tendsto (fun n ↦ eLpNorm (gradient (v n) - G) 2 (volume.restrict K)) atTop (𝓝 0))
    (hr : Tendsto (fun n ↦ eLpNorm (divergence (flux q (v n)) - f) 2 (volume.restrict K)) atTop (𝓝 0))

include hK hsub hq hη hb hv hg hf hd hr in
theorem hessian_cauchy :
    Tendsto (fun p : ℕ × ℕ ↦ size (hessian (v p.1) - hessian (v p.2)) (volume.restrict (plateau η : Set (Domain d)))) atTop (𝓝 0) := by
  have h₁ := size_diff_tendsto (μ := (volume.restrict K)) (f := G) (u := fun n ↦ gradient (v n)) (fun n ↦ mem_gradient (hv n) hK) hg hd
  have h₂ := size_diff_tendsto (μ := (volume.restrict K)) (f := f) (u := fun n ↦ divergence (flux q (v n)))
    (fun n ↦ mem_divergence (hv n) hq hK hsub) hf hr
  have ht := (h₂.add (h₁.const_mul (L+M))).const_mul (constant d a b)
  rw [mul_zero, add_zero, mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ size_nonneg _ _)
  intro p
  have h := smooth_estimate (v := v p.1-v p.2) hK hsub hq hη hb ((hv p.1).sub (hv p.2))
  have he : divergence (flux q (v p.1-v p.2)) =ᵐ[(volume.restrict K)]
      divergence (flux q (v p.1)) - divergence (flux q (v p.2)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using
      div_flux_sub hq (hv p.1) (hv p.2) (hsub hx)
  rw [hessian_sub (hv p.1) (hv p.2), gradient_sub (hv p.1) (hv p.2)] at h
  simp only [size, eLpNorm_congr_ae he] at h
  exact h

include hK hsub hq hη hb hv hg hf hd hr in
theorem hessian_limit :
    ∃ H : Domain d → Gradient d (Domain d), MemLp H 2 (volume.restrict (plateau η : Set (Domain d))) ∧
      Tendsto (fun n ↦ eLpNorm (hessian (v n) - H) 2 (volume.restrict (plateau η : Set (Domain d)))) atTop (𝓝 0) ∧
      HasWeakGradient (plateau η) G H ∧
      size H (volume.restrict (plateau η : Set (Domain d))) ≤ constant d a b * (size f (volume.restrict K) + (L+M)*size G (volume.restrict K)) := by
  have hi (n) := mem_hessian (hv n) hK hb.support
  let W := fun n ↦ (hi n).toLp (hessian (v n))
  have hc : CauchySeq W := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine (hessian_cauchy hK hsub hq hη hb hv hg hf hd hr).congr ?_
    intro p
    dsimp only [W]
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun n ↦ eLpNorm (hessian (v n) - ⇑H) 2 (volume.restrict (plateau η : Set (Domain d)))) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' W H).mp hH).congr ?_
    intro n
    exact eLpNorm_congr_ae ((hi n).coeFn_toLp.sub EventuallyEq.rfl)
  refine ⟨H, Lp.memLp H, ht, ?_, ?_⟩
  · have hgl : TendstoLocalL2 (plateau η) (fun n ↦ gradient (v n)) atTop G := by
      have hm := Measure.restrict_mono_set (volume : Measure (Domain d)) (plateau_subset hb.support)
      exact TendstoLocalL2.of_restrict (hg.mono_measure hm)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ ↦ zero_le)
          fun _ ↦ eLpNorm_mono_measure _ hm)
    refine ⟨hgl.locallyIntegrable, fun i ↦ ?_⟩
    have hh := TendstoLocalL2.of_restrict (Ω := plateau η) (F := fun n x ↦ hessian (v n) x i)
      (f := fun x ↦ H x i)
      ((Lp.memLp H).eval_piLp i) (entry_tendsto (μ := (volume.restrict (plateau η : Set (Domain d)))) (G := ⇑H) (A := fun n ↦ hessian (v n)) ht i)
    refine HasWeakDeriv.closed (fun n ↦ ?_) hgl hh
    have he : (fun x ↦ hessian (v n) x i) = coord i (gradient (v n)) :=
      funext fun x ↦ (coord_gradient (hv n) x i).symm
    rw [he]
    exact hasWeakDeriv_of_contDiffOn ((gradient_smooth (hv n)).of_le (by simp)).contDiffOn _
  · have h₁ := size_tendsto (μ := (volume.restrict K)) (f := G) (u := fun n ↦ gradient (v n)) (fun n ↦ mem_gradient (hv n) hK) hg hd
    have h₂ := size_tendsto (μ := (volume.restrict K)) (f := f) (u := fun n ↦ divergence (flux q (v n)))
      (fun n ↦ mem_divergence (hv n) hq hK hsub) hf hr
    exact le_of_tendsto_of_tendsto (size_tendsto (μ := (volume.restrict (plateau η : Set (Domain d)))) (f := ⇑H) (u := fun n ↦ hessian (v n)) hi (Lp.memLp H) ht)
      ((h₂.add (h₁.const_mul (L+M))).const_mul (constant d a b))
      (.of_forall fun n ↦ smooth_estimate hK hsub hq hη hb (hv n))

end Curvature.Elliptic.DifferenceQuotient
