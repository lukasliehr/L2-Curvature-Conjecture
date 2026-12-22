import Curvature.LeafInverse.Euclidean.Potential
import Curvature.Measure.Mollifier.H1

/-!
# The normalizing constant

For `st:a25-leaf-inverse:sobolev`. A locally integrable function with zero weak gradient is
constant almost everywhere, since its mollifications are constant and converge locally in `L¹`.
Subtracting the potential of the gradient leaves one constant. It is unique, and it vanishes
when the function has a finite norm with a finite exponent, since the volume of the space is
infinite.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.CZ Elliptic.Flat
open Sobolev (axis HasWeakGradient exists_unit_mollifier)

theorem ae_const_of_gradient_zero {f : X → ℝ} (h : HasWeakGradient ⊤ f (fun _ => (0 : X))) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  obtain ⟨ρ,_,_⟩ := exists_unit_mollifier (V := X)
  have hl : LocallyIntegrable f volume := locallyIntegrableOn_univ.mp h.1
  let r := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n => ρ.convolve (hr n) f
  have hc (n) : ContDiff ℝ ∞ (F n) := ρ.contDiff_convolve (hr n) hl
  have hd (n) (x) : fderiv ℝ (F n) x = 0 := by
    have hg := congrFun (ρ.gradient_convolve (hr n) h locallyIntegrable_zero) x
    have h₀ : ρ.convolve (hr n) (fun _ : X => (0 : X)) x = 0 := by
      simp [Sobolev.Mollifier.convolve]
    rw [h₀] at hg
    have hb : (fderiv ℝ (F n) x : X →ₗ[ℝ] ℝ) = 0 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by
        rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
        exact congrFun (congrArg WithLp.ofLp hg) i
    exact ContinuousLinearMap.coe_injective hb
  have hF (n) (x) : F n x = F n 0 :=
    is_const_of_fderiv_eq_zero ((hc n).differentiable (by simp)) (hd n) x 0
  have hK (m : ℕ) : Tendsto (fun n => ∫ x in closedBall (0:X) m, ‖F n x - f x‖) atTop (𝓝 0) :=
    ρ.tendsto_integral_convolve hl (isCompact_closedBall _ _) hr ht
  have hi (m : ℕ) : IntegrableOn f (closedBall (0:X) m) volume :=
    hl.integrableOn_isCompact (isCompact_closedBall _ _)
  have hj (m : ℕ) (a : ℝ) : IntegrableOn (fun _ : X => a) (closedBall (0:X) m) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  let v := volume.real (closedBall (0:X) (1:ℕ))
  have hv : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  let c := v⁻¹ * ∫ x in closedBall (0:X) (1:ℕ), f x
  have hl' : Tendsto (fun n => F n 0) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₀ := (hK 1).const_mul v⁻¹
    rw [mul_zero] at h₀
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h₀
    have he : F n 0 - c = v⁻¹ * ∫ x in closedBall (0:X) (1:ℕ), (F n x - f x) := by
      simp only [hF n]
      rw [integral_sub (hj 1 _) (hi 1),setIntegral_const,smul_eq_mul,mul_sub,
        inv_mul_cancel_left₀ hv.ne']
    rw [he,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hv).le]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_pos.mpr hv).le
  have hz (m : ℕ) : ∀ᵐ x ∂volume.restrict (closedBall (0:X) m), f x = c := by
    have hs : IntegrableOn (fun x => ‖c - f x‖) (closedBall (0:X) m) volume :=
      ((hj m c).sub (hi m)).norm
    have h₀ : ∫ x in closedBall (0:X) m, ‖c - f x‖ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => norm_nonneg _)
      have h₁ := ((tendsto_const_nhds (x := c)).sub hl').norm.const_mul
        (volume.real (closedBall (0:X) m))
      have h₂ := h₁.add (hK m)
      rw [sub_self,norm_zero,mul_zero,add_zero] at h₂
      refine ge_of_tendsto' h₂ fun n => ?_
      have h₃ : volume.real (closedBall (0:X) m) * ‖c - F n 0‖ =
          ∫ x in closedBall (0:X) m, ‖c - F n 0‖ := by rw [setIntegral_const,smul_eq_mul]
      have h₄ : IntegrableOn (fun x => ‖F n x - f x‖) (closedBall (0:X) m) volume := by
        simp only [hF n]
        exact ((hj m _).sub (hi m)).norm
      rw [h₃,← integral_add (hj m _) h₄]
      refine integral_mono hs ((hj m _).add h₄) fun x => ?_
      change ‖c - f x‖ ≤ ‖c - F n 0‖ + ‖F n x - f x‖
      rw [hF n x]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hs).mp h₀] with x hx
    exact (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm
  refine ⟨c,?_⟩
  filter_upwards [ae_all_iff.mpr fun m : ℕ =>
    (ae_restrict_iff' measurableSet_closedBall).mp (hz m)] with x hx
  obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
  exact hx m (mem_closedBall_zero_iff.mpr hm)

/-- A function whose weak gradient lies in `L^p` is the sum of a constant and a function in
`L^(3p/(3-p))`. -/
theorem normalized {p : ℝ} (hp : 1 < p) (hp' : p < 3) {U : X → ℝ} {G : Field}
    (h : HasWeakGradient ⊤ U G) (hG : MemLp G (ENNReal.ofReal p) volume) :
    ∃ c : ℝ, MemLp (fun x => U x - c) (ENNReal.ofReal (gain p)) volume ∧
      eLpNorm (fun x => U x - c) (ENNReal.ofReal (gain p)) volume ≤
        ENNReal.ofReal (gainCost p) * eLpNorm G (ENNReal.ofReal p) volume := by
  obtain ⟨w,hw,hb,hg⟩ := exists_potential hp hp' hG (weak_curlFree h)
  have hz : HasWeakGradient ⊤ (fun x => U x - w x) (fun _ => (0 : X)) := by
    have hU := locallyIntegrableOn_univ.mp h.1
    have hW := locallyIntegrableOn_univ.mp hg.1
    refine (hasWeakGradient_iff (hU.sub hW) locallyIntegrable_zero).mpr fun a φ hφ hk => ?_
    have h₁ := weak_equation h a hφ hk
    have h₂ := weak_equation hg a hφ hk
    have hi {v : X → ℝ} (hv : LocallyIntegrable v volume) :
        Integrable (fun x => v x * D a φ x) volume := by
      simpa only [smul_eq_mul,mul_comm] using
        hv.integrable_smul_left_of_hasCompactSupport (D_smooth a hφ).continuous (D_support a hk)
    have h₃ : ∫ x, (U x - w x) * D a φ x = (∫ x, U x * D a φ x) - ∫ x, w x * D a φ x := by
      simp only [sub_mul]
      exact integral_sub (hi hU) (hi hW)
    simp only [PiLp.zero_apply,zero_mul,integral_zero]
    change 0 = -∫ x, (U x - w x) * D a φ x
    rw [h₃]
    linarith
  obtain ⟨c,hc⟩ := ae_const_of_gradient_zero hz
  have he : (fun x => U x - c) =ᵐ[volume] w := hc.mono fun x hx => by
    dsimp only at hx ⊢
    linarith
  exact ⟨c,hw.ae_eq he.symm,(eLpNorm_congr_ae he).trans_le hb⟩

theorem constant_unique {q : ℝ≥0∞} (h₀ : q ≠ 0) (hq : q ≠ ⊤) {U : X → ℝ} {c d : ℝ}
    (hc : MemLp (fun x => U x - c) q volume) (hd : MemLp (fun x => U x - d) q volume) : c = d := by
  have h := hc.sub hd
  have he : ((fun x => U x - c) - fun x => U x - d) = fun _ : X => d - c := by
    funext x
    simp
  rw [he] at h
  rcases (memLp_const_iff h₀ hq).mp h with h | h
  · linarith
  · simp at h

/-- The constant vanishes for functions with a finite norm. -/
theorem constant_zero {q s : ℝ≥0∞} (h₀ : q ≠ 0) (hq : q ≠ ⊤) (hs₀ : s ≠ 0) (hs : s ≠ ⊤)
    {U : X → ℝ} {c : ℝ} (h : MemLp U q volume) (hc : MemLp (fun x => U x - c) s volume) :
    c = 0 := by
  by_contra hn
  have hp : ‖c‖₊ / 2 ≠ 0 := (half_pos (nnnorm_pos.mpr hn)).ne'
  have h₁ := h.meas_ge_lt_top h₀ hq hp
  have h₂ := hc.meas_ge_lt_top hs₀ hs hp
  have hu : (univ : Set X) ⊆ {x | ‖c‖₊ / 2 ≤ ‖U x‖₊} ∪ {x | ‖c‖₊ / 2 ≤ ‖U x - c‖₊} := by
    intro x _
    by_contra hx
    simp only [mem_union,mem_setOf_eq,not_or,not_le] at hx
    have h₃ := nnnorm_sub_le (U x) (U x - c)
    rw [sub_sub_cancel] at h₃
    have h₄ := add_lt_add hx.1 hx.2
    rw [add_halves] at h₄
    exact absurd h₃ (not_le.mpr h₄)
  have h₃ := (measure_mono hu).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩))
  simp at h₃

end Curvature.LeafInverse
