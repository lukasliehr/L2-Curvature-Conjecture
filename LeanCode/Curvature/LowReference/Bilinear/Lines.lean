import Curvature.Atoms.Slicing
import Curvature.LowReference.Bilinear.Contraction
import Curvature.LowReference.Bilinear.Pointwise

/-!
# Normal lines and radial data

For `st:fd180-2:regional`. Along a normal line `t ↦ (t,x)` the phase `u_σ` has the derivative
`-σ n/b`, which has a constant sign and is at most two in absolute value. So the integral of
`n b⁻¹ |p(u)|` over the line is at most `√(2s) ‖p‖₂` for a Borel function p on the levels. For a
scalar U with radial data the components of `n ∑_a ε_{ial} e_a U` therefore have a line integral
of at most `4π √s p_U` for almost every label x.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint)
open Optical.AngularGeometry.NormalSlab (time_deriv)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace PhasePair

variable {S s : ℝ} {B : Framed S} (Q : PhasePair B) (σ : Sign) (θ : Sphere) (x : Space)

/-- Along a normal line the derivative of the phase is `-σ n/b`. -/
theorem line_deriv {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => Q.phase σ θ (t,x))
      (-σ.val * (B.n (t,x) * Q.slope σ θ (t,x))) (Icc 0 S) t := by
  have hz : ((t,x) : ChartPoint) ∈ slab S := ⟨ht,mem_univ _⟩
  have hd := Q.phase_diff σ θ hz
  have he : fderivWithin ℝ (Q.phase σ θ) (slab S) (t,x) ((1:ℝ),(0:Space)) =
      -σ.val * (B.n (t,x) * Q.slope σ θ (t,x)) := by
    rw [deriv_split B hz hd,Q.rate_eq σ θ hz,map_zero]
    ring
  exact he ▸ time_deriv (J := B.times) hd

/-- The integral of `n b⁻¹ |p(u_σ)|` over a normal line is at most `√(2s) ‖p‖₂`. -/
theorem line_bound (hs : s ∈ Icc 0 S) (hn : ∀ z ∈ slab S, B.n z ≤ 1)
    (hb : ∀ z ∈ slab S, Q.slope σ θ z ≤ 2) {h : ℝ → ℂ} (hh : Measurable h) :
    ∫⁻ t in Icc 0 s, ENNReal.ofReal (B.n (t,x) * Q.slope σ θ (t,x)) *
        ‖h (Q.phase σ θ (t,x))‖ₑ ≤
      ENNReal.ofReal √(2*s) * (∫⁻ v, ‖h v‖ₑ ^ 2) ^ (1/2:ℝ) := by
  rcases hs.1.eq_or_lt with rfl | hp
  · rw [Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,
      lintegral_zero_measure]
    exact zero_le
  have hN : eLpNorm h 2 volume = (∫⁻ v, ‖h v‖ₑ ^ 2) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [← hN]
  by_cases hf : eLpNorm h 2 volume = ⊤
  · rw [hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by linarith))).ne']
    exact le_top
  have hm : MemLp h 2 volume := ⟨hh.aestronglyMeasurable,lt_top_iff_ne_top.mpr hf⟩
  have hI : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have hp' {t : ℝ} (ht : t ∈ Icc 0 S) : 0 < B.n (t,x) * Q.slope σ θ (t,x) :=
    mul_pos (B.n_pos ⟨ht,mem_univ _⟩) (Q.slope_pos σ θ ⟨ht,mem_univ _⟩)
  have ha {t : ℝ} (ht : t ∈ Icc 0 S) : |-σ.val * (B.n (t,x) * Q.slope σ θ (t,x))| =
      B.n (t,x) * Q.slope σ θ (t,x) := by
    rw [abs_mul,abs_neg,Dispersive.Rays.TransportedDatum.sign_abs,one_mul,abs_of_pos (hp' ht)]
  have h₁ := Atoms.slicing_l2 (u := fun t => Q.phase σ θ (t,x))
    (d := fun t => -σ.val * (B.n (t,x) * Q.slope σ θ (t,x))) (D := 2) hs.1
    (fun t ht => (Q.line_deriv σ θ x (hI ht)).continuousWithinAt.mono hI)
    (fun t ht => (Q.line_deriv σ θ x (hI (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))) (by
        rcases σ.property with h | h
        · refine Or.inl fun t ht => ?_
          simp only [h,neg_neg,one_mul]
          exact hp' (hI (Ioo_subset_Icc_self ht))
        · refine Or.inr fun t ht => ?_
          simp only [h,neg_mul,one_mul]
          exact neg_neg_of_pos (hp' (hI (Ioo_subset_Icc_self ht)))) two_pos.le (fun t ht => by
    have hz : ((t,x) : ChartPoint) ∈ slab S := ⟨hI (Ioo_subset_Icc_self ht),mem_univ _⟩
    rw [ha hz.1]
    exact (mul_le_mul (hn _ hz) (hb _ hz) (Q.slope_pos σ θ hz).le zero_le_one).trans
      (one_mul _).le) hm
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_lpNorm hm] at h₁
  refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_)) h₁
  exact congrArg (fun r => ENNReal.ofReal r * _) (ha (hI ht)).symm

end PhasePair

namespace Geometry

variable {S d : ℝ} (G : Geometry S d) {U : ChartPoint → ℝ} (X : G.RadialData U)

/-- The rows of the cross product with the unit gradient are at most one. -/
theorem unit_row (σ : Sign) (θ : Sphere) {z : ChartPoint} (hz : z ∈ slab S) (i l : Fin 3) :
    |∑ a, G.phases.unitEntry σ θ a z * epsilon i a l| ≤ 1 := by
  refine (ProductSlab.dot_le _ _).trans ?_
  rw [G.phases.unitEntry_square σ θ G.maximal hz,Real.sqrt_one,one_mul]
  refine Real.sqrt_le_one.mpr ?_
  fin_cases i <;> fin_cases l <;> simp [epsilon,barL,barR]

/-- The contracted radial integrand of a row is at most `b⁻¹ |G|`. -/
theorem contracted_row (i l : Fin 3) (q : G.labelled.full.J × Space)
    (w : X.labels.Γ × Sphere) :
    X.contracted (fun a _ => epsilon i a l) q w ≤
      ENNReal.ofReal (G.phases.slope (X.sign w.1) w.2 (incl q)) *
        ‖X.G (w.1,(w.2,G.phases.phase (X.sign w.1) w.2 (incl q)))‖ₑ := by
  by_cases hz : X.birth w.1 ≤ cutClock G.labelled.full.J q
  · rw [X.contracted_normal _ hz,G.radialPhases_b,inv_inv]
    refine mul_le_mul_left (mul_le_of_le_one_right' ?_) _
    have h := G.radialPhases_normal (fun a _ => epsilon i a l) (X.sign w.1) w.2 q
    refine (congrArg (‖·‖ₑ) h).trans_le ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.mpr
      (G.unit_row _ _ (incl_mem_slab (B := G.toFramed) q) i l)
  · rw [Recovery.SignedData.contracted,if_neg hz]
    exact zero_le

/-- The radial bound of a row for almost every label and almost every time. -/
theorem row_ae (hU : ContDiffOn ℝ ∞ U (slab S)) (i l : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ t ∂volume.restrict (Icc 0 S),
      ∀ q : G.labelled.full.J × Space, incl q = (t,x) →
        ENNReal.ofReal |∑ a, epsilon i a l * G.ds U a (t,x)| ≤
          ∫⁻ w, X.contracted (fun a _ => epsilon i a l) q w ∂X.labels.ν.prod Angular.σ := by
  have h := X.contraction_le (fun a _ => epsilon i a l)
  have hu : cutClock G.labelled.full.J ⁻¹' Icc 0 S = univ :=
    eq_univ_of_forall fun q => q.1.property
  rw [hu,Measure.restrict_univ] at h
  let P (z : ChartPoint) : Prop := ∀ q : G.labelled.full.J × Space, incl q = z →
    ENNReal.ofReal |∑ a, epsilon i a l * G.ds U a z| ≤
      ∫⁻ w, X.contracted (fun a _ => epsilon i a l) q w ∂X.labels.ν.prod Angular.σ
  have e := WaveFlux.incl_measurableEmbedding G.labelled.full.J
  have h₁ : ∀ᵐ q ∂G.labelled.vol G.labelled.full, P (incl q) := h.mono fun q hq p hp => by
    obtain rfl := e.injective hp
    refine le_trans (le_of_eq ?_) hq
    rw [← Real.enorm_eq_ofReal_abs]
    refine congrArg (‖·‖ₑ) (Finset.sum_congr rfl fun a _ => ?_)
    exact (mul_comm _ _).trans (congrArg (· * epsilon i a l) (congrFun (G.labelled_d hU a) p).symm)
  have h₂ : ∀ᵐ z ∂G.dV, P z := by
    rw [← G.labelled_vol]
    exact e.ae_map_iff.mpr h₁
  have h₃ : ∀ᵐ z ∂(volume.restrict (Icc 0 S)).prod (volume : Measure Space), P z := by
    have hd : AEMeasurable (fun z => ENNReal.ofReal (G.n z * G.density z))
        ((volume.restrict (Icc 0 S)).prod (volume : Measure Space)) :=
      (Optical.Lapse.Fields.slab_aemeasurable
        (G.lapse_borel.mul G.metricFamily.density_measurable)).ennreal_ofReal
    have hs : ∀ᵐ z ∂(volume.restrict (Icc 0 S)).prod (volume : Measure Space), z ∈ slab S := by
      have hr := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
        (Icc 0 S) univ
      rw [Measure.restrict_univ] at hr
      rw [hr]
      exact ae_restrict_mem (measurableSet_Icc.prod .univ)
    filter_upwards [(ae_withDensity_iff' hd).mp h₂,hs] with z hz hz'
    exact hz (ENNReal.ofReal_pos.mpr
      (mul_pos (G.n_pos hz') (G.metricFamily.density_pos hz'))).ne'
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
    (μ := (volume : Measure Space)) (ν := volume.restrict (Icc 0 S))).quasiMeasurePreserving.ae h₃)

/-- For almost every label the line integral of a row is at most `4π √s p_U`. -/
theorem line_row (hU : ContDiffOn ℝ ∞ U (slab S))
    (hb : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2) (i l : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Space), ∀ s ∈ Icc 0 S,
      ∫⁻ t in Icc 0 s, ENNReal.ofReal (G.n (t,x) * |∑ a, epsilon i a l * G.ds U a (t,x)|) ≤
        ENNReal.ofReal (4 * Real.pi * √s) * ENNReal.ofReal X.budget := by
  filter_upwards [G.row_ae X hU i l] with x hx s hs
  have h₀ : (0:ℝ) ≤ S := G.length.le
  let q (t : ℝ) : G.labelled.full.J × Space := (projIcc 0 S h₀ t,x)
  have hI {t : ℝ} (ht : t ∈ Icc 0 s) : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hs.2⟩
  have hq {t : ℝ} (ht : t ∈ Icc 0 s) : incl (q t) = (t,x) :=
    Prod.ext (congrArg Subtype.val (projIcc_of_mem h₀ (hI ht))) rfl
  have hn (t : ℝ) : 0 ≤ G.n (incl (q t)) :=
    (G.n_pos (incl_mem_slab (B := G.toFramed) (q t))).le
  let V (a : Fin 3) (_ : G.labelled.full.J × Space) : ℝ := epsilon i a l
  have mp : Measurable (projIcc 0 S h₀) := continuous_projIcc.measurable
  have mq : Measurable q := mp.prodMk measurable_const
  have mc : Measurable fun t => ENNReal.ofReal (G.n (incl (q t))) :=
    ((G.labelled_borel G.lapse_borel).comp mq).ennreal_ofReal
  have mC : Measurable fun y : ℝ × (X.labels.Γ × Sphere) =>
      ENNReal.ofReal (G.n (incl (q y.1))) * X.contracted V (q y.1) y.2 :=
    (mc.comp measurable_fst).mul ((X.measurable_contracted G.radial_clock G.radial_components
      fun _ => measurable_const).comp ((mq.comp measurable_fst).prodMk measurable_snd))
  calc _ ≤ ∫⁻ t in Icc 0 s, ∫⁻ w, ENNReal.ofReal (G.n (incl (q t))) * X.contracted V (q t) w
          ∂X.labels.ν.prod Angular.σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hx,
          ae_restrict_mem measurableSet_Icc] with t h ht
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hq ht,
          ENNReal.ofReal_mul (G.n_pos ⟨hI ht,mem_univ _⟩).le]
        exact mul_le_mul_right (h (q t) (hq ht)) _
    _ = ∫⁻ w, (∫⁻ t in Icc 0 s, ENNReal.ofReal (G.n (incl (q t))) * X.contracted V (q t) w)
          ∂X.labels.ν.prod Angular.σ :=
        lintegral_lintegral_swap (μ := volume.restrict (Icc 0 s)) (ν := X.labels.ν.prod Angular.σ)
          (f := fun t w => ENNReal.ofReal (G.n (incl (q t))) * X.contracted V (q t) w)
            mC.aemeasurable
    _ ≤ ∫⁻ w, ENNReal.ofReal √(2*s) * (∫⁻ v, ‖X.G (w.1,(w.2,v))‖ₑ ^ 2) ^ (1/2:ℝ)
          ∂X.labels.ν.prod Angular.σ := by
        refine lintegral_mono fun w => ?_
        refine le_trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
          (G.phases.line_bound (X.sign w.1) w.2 x hs G.lapse (hb _ _)
            (h := fun v => X.G (w.1,(w.2,v)))
              (X.measurable_G.comp (measurable_prodMk_left.comp measurable_prodMk_left)))
        refine (mul_le_mul_right (G.contracted_row X i l (q t) w) _).trans (le_of_eq ?_)
        rw [← mul_assoc,← ENNReal.ofReal_mul (hn t),hq ht]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right X.line_mass _).trans (le_of_eq ?_)
        rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        refine congrArg (fun r => ENNReal.ofReal r * _) ?_
        rw [Real.sqrt_mul two_pos.le]
        have h2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        linear_combination 2 * Real.pi * √s * h2

end Geometry
end Curvature.Strategy.Provisional
