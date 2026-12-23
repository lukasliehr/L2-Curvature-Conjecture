import Curvature.Coulomb.Window.Paths
import Curvature.ProductSlab.Representatives

/-!
# The normalized lapse as a path in the energy space

Lemma `st:fd180-3:lapse-path`. The spatial gradient is an isometry of the gradient completion onto a
closed subspace. A continuously differentiable path of gradients in `L²` therefore lifts to the
energy space. The limit of the lapse at infinity removes the constant, and the derivative of the
path is the class of the pointwise time derivative.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Hilbert.NormalLapse

open scoped Sobolev.Homogeneous
open ProductSlab (energy energyL gradientL energy_gradient energy_value euclidean_decomposition)
open Sobolev (ScalarEnergy classicalGradient)
open Sobolev.Homogeneous (DotH1 Gradients)

local notation "E₃" => Angular.Space

/-- A function in `L⁶` up to a constant with limit zero at infinity has constant zero. -/
theorem constant_zero {f : E₃ → ℝ} {c : ℝ} (hf : MemLp (fun x => f x - c) 6 volume)
    (hl : Tendsto f (cocompact E₃) (𝓝 0)) : c = 0 := by
  by_contra hc
  have hp : 0 < |c| / 2 := by positivity
  have he : ∀ᶠ x in cocompact E₃, |f x| < |c| / 2 := by
    filter_upwards [hl.eventually (Metric.ball_mem_nhds 0 hp)] with x hx
    simpa [Real.norm_eq_abs] using hx
  obtain ⟨K,hK,hKc⟩ := mem_cocompact.mp he
  have hs : Kᶜ ⊆ {x | ENNReal.ofReal (|c| / 2) ≤ ‖f x - c‖ₑ} := by
    intro x hx
    have h₁ : |f x| < |c| / 2 := hKc hx
    change _ ≤ ‖f x - c‖ₑ
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_sub_abs_le_abs_sub c (f x)
    rw [Real.norm_eq_abs,abs_sub_comm]
    linarith
  have hm : volume {x | ENNReal.ofReal (|c| / 2) ≤ ‖f x - c‖ₑ} < ⊤ :=
    hf.meas_ge_lt_top' (by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr hp).ne'
  have hu : (volume : Measure E₃) univ = ⊤ := measure_univ_of_isAddLeftInvariant _
  have : (volume : Measure E₃) univ < ⊤ := by
    rw [← union_compl_self K]
    exact (measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,(measure_mono hs).trans_lt hm⟩)
  exact this.ne hu

/-- The norm derivative of a curve of classes is represented by the pointwise derivative. -/
theorem derivative_class {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J) {W : ℝ → Lp ℝ p μ}
    {W' : Lp ℝ p μ} (hd : HasDerivWithinAt W W' J t) {f : ℝ → Y → ℝ} {f' : Y → ℝ}
    (hW : ∀ s ∈ J, W s =ᵐ[μ] f s) (hf : ∀ x, HasDerivWithinAt (fun s => f s x) (f' x) J t) :
    W' =ᵐ[μ] f' := by
  have hd₁ := hasDerivWithinAt_iff_tendsto_slope.mp hd
  haveI : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp
    (uniqueDiffWithinAt_iff_accPt.mp hu)
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[J \ {t}] t)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hr).2
  have hr' := hr.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ,hφ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hd₁.comp hr')).exists_seq_tendsto_ae
  have hk : ∀ᵐ x ∂μ, ∀ k, (slope W t (r (k+N)) : Y → ℝ) x =
      slope (fun s => f s x) t (r (k+N)) := by
    refine ae_all_iff.mpr fun k => ?_
    have hk := hN (k+N) (Nat.le_add_left _ _)
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r (k+N) - t)⁻¹ (W (r (k+N)) - W t),
      Lp.coeFn_sub (W (r (k+N))) (W t),hW _ hk.1,hW t ht] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,slope_def_module]
  filter_upwards [hae,hk] with x hx hk
  refine tendsto_nhds_unique hx ?_
  have hp := (hasDerivWithinAt_iff_tendsto_slope.mp (hf x)).comp (hr'.comp hφ.tendsto_atTop)
  exact hp.congr fun k => (hk (φ k)).symm

/-- **Lemma** `st:fd180-3:lapse-path`. -/
theorem lapse_path {S : ℝ} (hS : 0 < S) {n : ℝ × E₃ → ℝ}
    (hn : ContDiffOn ℝ ∞ n (Icc 0 S ×ˢ univ))
    (hl : ∀ t ∈ Icc 0 S, Tendsto (fun x => n (t,x)) (cocompact E₃) (𝓝 1))
    {G : ℝ → Gradients ℝ} (hG : ContDiffOn ℝ 1 G (Icc 0 S))
    (he : ∀ t ∈ Icc 0 S, G t =ᵐ[volume] classicalGradient fun x => n (t,x)) :
    ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - n (t,x)) ∧
      (∀ t ∈ Icc 0 S, ScalarEnergy.gradient (w t) = -G t) ∧
      ∀ t ∈ Icc 0 S, ScalarEnergy.value (derivWithin w (Icc 0 S) t) =ᵐ[volume]
        fun x => -fderivWithin ℝ n (Icc 0 S ×ˢ univ) (t,x) (1,0) := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 S) : MapsTo (fun x : E₃ => (t,x)) univ (Icc 0 S ×ˢ univ) :=
    fun x _ => ⟨ht,mem_univ x⟩
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) : ContDiff ℝ 1 fun x => n (t,x) :=
    contDiffOn_univ.mp ((hn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hm t ht)).of_le
      (by simp))
  have hx (t : ℝ) (ht : t ∈ Icc 0 S) : ∃ u : DotH1 ℝ ℝ,
      u.value =ᵐ[volume] (fun x => 1 - n (t,x)) ∧ gradientL u = -G t := by
    have hc : ContDiff ℝ 1 fun x => 1 - n (t,x) := contDiff_const.sub (hs t ht)
    have hg : classicalGradient (fun x => 1 - n (t,x)) =
        fun x => -classicalGradient (fun x => n (t,x)) x := by
      funext x
      ext j
      simp [classicalGradient,fderiv_const_sub]
    have hq : MemLp (classicalGradient fun x => 1 - n (t,x)) 2 volume := by
      rw [hg]
      exact ((Lp.memLp (G t)).ae_eq (he t ht)).neg
    obtain ⟨u,c,h₆,hu,hd⟩ := euclidean_decomposition hc hq
    have h₀ : Tendsto (fun x => 1 - n (t,x)) (cocompact E₃) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hl t ht)
    have hcz := constant_zero h₆ h₀
    obtain ⟨v,rfl⟩ := energy.surjective u
    refine ⟨v,?_,Lp.ext ?_⟩
    · rw [← energy_value]
      filter_upwards [hu] with x hx
      rw [hx,hcz,sub_zero]
    · change v.gradient =ᵐ[volume] _
      rw [← energy_gradient]
      filter_upwards [hd,Lp.coeFn_neg (G t),he t ht] with x hx h₁ h₂
      rw [hx,h₁,hg,Pi.neg_apply,h₂]
  classical
  let y : ℝ → DotH1 ℝ ℝ := fun t => if ht : t ∈ Icc 0 S then (hx t ht).choose else 0
  have hy (t : ℝ) (ht : t ∈ Icc 0 S) : (y t).value =ᵐ[volume] (fun x => 1 - n (t,x)) ∧
      gradientL (y t) = -G t := by
    change (if ht : t ∈ Icc 0 S then (hx t ht).choose else 0).value =ᵐ[volume] _ ∧
      gradientL (if ht : t ∈ Icc 0 S then (hx t ht).choose else 0) = _
    rw [dif_pos ht]
    exact (hx t ht).choose_spec
  have hu : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hyc : ContDiffOn ℝ 1 y (Icc 0 S) := by
    have h₁ : ContDiffOn ℝ (1 : ℕ∞) (gradientL ∘ y) (Icc 0 S) :=
      hG.neg.congr fun t ht => (hy t ht).2
    obtain ⟨u,hu'⟩ := (Time.contDiffOn_iff_jet hu).mp h₁
    obtain ⟨v,hv⟩ := Coulomb.Window.lift_jet gradientL hu hu'
    exact (Time.contDiffOn_iff_jet hu).mpr ⟨v,hv⟩
  have hw : ContDiffOn ℝ 1 (fun t => energyL (y t)) (Icc 0 S) :=
    energyL.contDiff.comp_contDiffOn hyc
  have hv (t : ℝ) (ht : t ∈ Icc 0 S) :
      ScalarEnergy.value (energyL (y t)) =ᵐ[volume] fun x => 1 - n (t,x) := by
    change ScalarEnergy.value (energy (y t)) =ᵐ[volume] _
    rw [energy_value]
    exact (hy t ht).1
  refine ⟨fun t => energyL (y t),hw,hv,fun t ht => (hy t ht).2,fun t ht => ?_⟩
  have hd := ((hw.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hd' := (ScalarEnergy.value.hasFDerivAt (x := energyL (y t))).comp_hasDerivWithinAt t hd
  refine derivative_class (hu t ht) ht hd' hv fun x => ?_
  have h := ((hn.differentiableOn (by simp)) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s : ℝ => (s,x)) (Icc 0 S) (Icc 0 S ×ˢ univ) := fun s hs => ⟨hs,mem_univ x⟩
  exact (h.comp_hasDerivWithinAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt hm).const_sub 1

end Curvature.Hilbert.NormalLapse
