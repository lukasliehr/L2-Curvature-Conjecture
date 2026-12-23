import Curvature.ProductSlab.Completed.Forcing

/-!
# Identification of the square integrable forcing terms with `L²(dV)`

Last part of `st:fd160-1:forcing-norms`. The density `n√det g` of `dV` relative to `dt dx` lies
between `1/2 Λ^{-3/2}` and `Λ^{3/2}`. Hence restriction of the joint representative to the strip
identifies `L²(I;L²(dx))` with `L²(dV)`. The collected statement `CommonChart.forcing_norms`
contains the equivalence of all three geometric norms with the Bochner norms.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace Framed

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ}

variable (D W) in
/-- The density of the slices is the one of their forms. -/
theorem density_form (q : W.J × Space) :
    D.density W q = Restart.Completed.density (D.form W q.1 q.2) := by
  have h := D.riemannian (D.time W q.1)
  refine Eq.trans ?_ (CoordinateDensity.density_eq (d := 3) h q.2)
  change CoordinateDensity.density (d := 3) (inducedField 𝓘(ℝ,Space) A (slice q.1)
    (D.metric W)) q.2 = _
  rw [D.slice_metric W q.1]

variable (hc : D.Cut W lam K)
include hc

theorem Cut.volume_density (q : W.J × Space) : D.n W q * D.density W q ≤ lam ^ (3/2:ℝ) ∧
    1 ≤ 2 * lam ^ (3/2:ℝ) * (D.n W q * D.density W q) := by
  obtain ⟨h₁,h₂⟩ := (hc.elliptic D W q.1 q.2).density_bounds
  rw [D.density_form W q]
  obtain ⟨h₃,h₄⟩ := hc.lapse q
  have hp := D.density_pos W q
  rw [D.density_form W q] at hp
  constructor
  · nlinarith
  · nlinarith

theorem Cut.vol_le : D.vol W ≤ ENNReal.ofReal (lam ^ (3/2:ℝ)) • (W.dt.prod volume) := by
  rw [D.vol_eq W,← withDensity_const]
  exact withDensity_mono (.of_forall fun q => ENNReal.ofReal_le_ofReal (hc.volume_density q).1)

theorem Cut.le_vol :
    W.dt.prod volume ≤ ENNReal.ofReal (2 * lam ^ (3/2:ℝ)) • D.vol W := by
  have hl : 0 ≤ 2 * lam ^ (3/2:ℝ) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (zero_le_one.trans hc.one_le_lam) _)
  rw [D.vol_eq W,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := W.dt.prod (volume : Measure Space))]
  refine withDensity_mono (.of_forall fun q => ?_)
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul hl]
  exact ENNReal.one_le_ofReal.mpr (hc.volume_density q).2

/-- The measures `dV` and `dt dx` have the same square integrable functions. -/
theorem Cut.total_bounds {E : Type*} [NormedAddCommGroup E] (f : W.J × Space → E) :
    D.total W 2 f ≤ ENNReal.ofReal (lam ^ (3/4:ℝ)) * eLpNorm f 2 (W.dt.prod volume) ∧
      eLpNorm f 2 (W.dt.prod volume) ≤ ENNReal.ofReal (√2 * lam ^ (3/4:ℝ)) * D.total W 2 f := by
  have hl : 0 < lam := zero_lt_one.trans_le hc.one_le_lam
  have h₁ : ENNReal.ofReal (lam ^ (3/2:ℝ)) ^ (1 / (2:ℝ≥0∞)).toReal =
      ENNReal.ofReal (lam ^ (3/4:ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hl _),← Real.rpow_mul hl.le]
    norm_num
  have h₂ : ENNReal.ofReal (2 * lam ^ (3/2:ℝ)) ^ (1 / (2:ℝ≥0∞)).toReal =
      ENNReal.ofReal (√2 * lam ^ (3/4:ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hl _)),
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hl.le _),← Real.rpow_mul hl.le,
      Real.sqrt_eq_rpow]
    norm_num
  constructor
  · refine (eLpNorm_mono_measure f hc.vol_le).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),h₁,smul_eq_mul]
  · refine (eLpNorm_mono_measure f hc.le_vol).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),h₂,smul_eq_mul]
    rfl

theorem Cut.memLp_vol {E : Type*} [NormedAddCommGroup E] {f : W.J × Space → E} :
    MemLp f 2 (D.vol W) ↔ MemLp f 2 (W.dt.prod volume) := by
  have ha : W.dt.prod volume ≪ D.vol W :=
    Measure.absolutelyContinuous_of_le_smul hc.le_vol
  exact ⟨fun h => ⟨h.1.mono_ac ha,(hc.total_bounds f).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩,
    fun h => ⟨h.1.mono_ac (D.vol_absolutelyContinuous W),(hc.total_bounds f).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩⟩

/-- The joint representative of a curve of square integrable classes on the strip. -/
theorem Cut.square_bounds {F : ℝ → Square ℂ} {f : ℝ × Space → ℂ}
    (hf : Joint W.a W.b (fun t => F t) f) :
    D.total W 2 (f ∘ incl) ≤ ENNReal.ofReal (lam ^ (3/4:ℝ)) * eLpNorm F 2 (stripTime W.a W.b) ∧
      eLpNorm F 2 (stripTime W.a W.b) ≤
        ENNReal.ofReal (√2 * lam ^ (3/4:ℝ)) * D.total W 2 (f ∘ incl) := by
  have h : eLpNorm (f ∘ incl) 2 (W.dt.prod volume) = eLpNorm F 2 (stripTime W.a W.b) :=
    (eLpNorm_comp_measurePreserving hf.measurable.aestronglyMeasurable (incl_preserving W)).trans
      hf.norm_eq
  rw [← h]
  exact hc.total_bounds _

/-- Every class in `L²(dV)` comes from a unique element of `L²(I;L²(dx))`. -/
theorem Cut.square_exists {g : W.J × Space → ℂ} (hg : MemLp g 2 (D.vol W)) :
    ∃ F : SquareForcing W.a W.b, (∃ f, Joint W.a W.b (fun t => F t) f ∧
      f ∘ incl =ᵐ[D.vol W] g) ∧ ∀ F' : SquareForcing W.a W.b, ∀ f',
        Joint W.a W.b (fun t => F' t) f' → f' ∘ incl =ᵐ[D.vol W] g → F' = F := by
  letI := Restart.Completed.Background.separable_slices 3
  have ha : W.dt.prod volume ≪ D.vol W := Measure.absolutelyContinuous_of_le_smul hc.le_vol
  have hu {F F' : SquareForcing W.a W.b} {f f' : ℝ × Space → ℂ}
      (hf : Joint W.a W.b (fun t => F t) f) (hf' : Joint W.a W.b (fun t => F' t) f')
      (h : f ∘ incl =ᵐ[D.vol W] g) (h' : f' ∘ incl =ᵐ[D.vol W] g) : F' = F := by
    have he : f' ∘ incl =ᵐ[W.dt.prod volume] f ∘ incl := ha.ae_le (h'.trans h.symm)
    have h₁ : f' =ᵐ[(stripTime W.a W.b).prod volume] f := by
      rw [← (incl_preserving W).map_eq]
      exact (incl_measurable W).ae_map_iff.mpr he
    refine Lp.ext ?_
    filter_upwards [hf.slices,hf'.slices,Measure.ae_ae_of_ae_prod h₁] with t h₂ h₃ h₄
    exact Lp.ext (EventuallyEq.trans h₃.symm (EventuallyEq.trans h₄ h₂))
  have hg' := hc.memLp_vol.mp hg
  let f₀ : ℝ × Space → ℂ := Function.extend incl g 0
  have he : f₀ ∘ incl = g :=
    funext fun q => (incl_measurable W).injective.extend_apply g 0 q
  have hf₀ : MemLp f₀ 2 ((stripTime W.a W.b).prod volume) := by
    rw [← (incl_preserving W).map_eq]
    exact (incl_measurable W).memLp_map_measure_iff.mpr (he.symm ▸ hg')
  let f := hf₀.1.mk f₀
  have hm : StronglyMeasurable f := hf₀.1.stronglyMeasurable_mk
  have hf : MemLp f 2 ((stripTime W.a W.b).prod volume) := hf₀.ae_eq hf₀.1.ae_eq_mk
  have hfg : f ∘ incl =ᵐ[D.vol W] g := by
    refine D.vol_absolutelyContinuous W ?_
    have h := (incl_preserving W).quasiMeasurePreserving.ae hf₀.1.ae_eq_mk
    filter_upwards [h] with q hq
    exact hq.symm.trans (congrFun he q)
  obtain ⟨Φ,hΦ⟩ := Restart.Completed.Background.interval_slices ℂ ℂ (Icc W.a W.b) 3
  have hj : Joint W.a W.b (fun t => Φ (hf.toLp f) t) f := by
    refine ⟨hm.measurable,?_⟩
    filter_upwards [hΦ f hf,Fourier.ProductL2.slice_mem hm hf] with t ht hs
    rw [ht]
    exact (Fourier.ProductL2.coe_slice hs).symm
  exact ⟨Φ (hf.toLp f),⟨f,hj,hfg⟩,fun F' f' hf' h' => hu hj hf' hfg h'⟩

end Framed

/-- Lemma `st:fd160-1:forcing-norms`, the equivalence of the geometric and the Bochner norms. -/
theorem CommonChart.forcing_norms {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}
    (hc : CommonChart D W Λ K ε M η) :
    (∀ F : SumForcing W.a W.b, D.sumNorm W F ≤ ENNReal.ofReal (Λ ^ (3/4:ℝ)) * ‖F‖ₑ ∧
      ‖F‖ₑ ≤ ENNReal.ofReal (Λ ^ (3/4:ℝ)) * D.sumNorm W F) ∧
    (∀ F : HomForcing W.a W.b, D.homNorm W F ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ ∧
      ‖F‖ₑ ≤ ENNReal.ofReal (√2 * Λ ^ (5/4:ℝ)) * D.homNorm W F) ∧
    (∀ F : SquareForcing W.a W.b, ∀ f, Joint W.a W.b (fun t => F t) f →
      D.total W 2 (f ∘ incl) ≤ ENNReal.ofReal (Λ ^ (3/4:ℝ)) * ‖F‖ₑ ∧
      ‖F‖ₑ ≤ ENNReal.ofReal (√2 * Λ ^ (3/4:ℝ)) * D.total W 2 (f ∘ incl)) ∧
    ∀ g : W.J × Space → ℂ, MemLp g 2 (D.vol W) → ∃! F : SquareForcing W.a W.b,
      ∃ f, Joint W.a W.b (fun t => F t) f ∧ f ∘ incl =ᵐ[D.vol W] g := by
  refine ⟨fun F => ?_,fun F => ?_,fun F f hf => ?_,fun g hg => ?_⟩
  · rw [Lp.enorm_def]
    exact hc.cut.sum_bounds F
  · rw [Lp.enorm_def]
    exact hc.cut.hom_bounds F
  · rw [Lp.enorm_def]
    exact hc.cut.square_bounds hf
  · obtain ⟨F,hF,hu⟩ := hc.cut.square_exists hg
    exact ⟨F,hF,fun F' ⟨f',hf',h'⟩ => hu F' f' hf' h'⟩

end Curvature.ProductSlab
