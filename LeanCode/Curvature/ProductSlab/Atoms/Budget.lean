import Curvature.ProductSlab.Atoms.Weak

/-!
# Costs and scalars of the atom data

The cost `b(h) = Σ_σ‖λh_σ‖₂` of Definition `st:fm163-1:atom-data` is a continuous seminorm with
`b(h) ≤ √2‖h‖`. For a complex spectral space in the complex convention the local derivative maps are
complex linear. The final statement collects the properties of the local maps.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Impulse (SmoothPair along component componentL componentL_apply component_neg component_pos
  halfWave spectralWeight sum_sign)
open Restart.Completed (ofFunction)
open Restart.Completed.Annular (waveIntegral)
open Strichartz (Coefficients)
open Wave (Point)
open Wave.Normal

section Weights

/-- The function `λh_σ`. -/
def radial (c : Coefficients) (ε : Sign) (ξ : Space) : ℂ := (‖ξ‖:ℂ) * component (c ξ) ε

theorem radial_measurable (c : Coefficients) (ε : Sign) : Measurable (radial c ε) := by
  have h : (fun ξ => component (c ξ) ε) = fun ξ => componentL ε (c ξ) :=
    funext fun ξ => (componentL_apply ε _).symm
  refine (Complex.measurable_ofReal.comp measurable_norm).mul ?_
  rw [h]
  exact (componentL ε).continuous.measurable.comp (Coefficients.borel c)

theorem square_lintegral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (g : α → E) : eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) two_ne_zero
  simpa using h

/-- `Σ_σ‖λh_σ‖₂² = ‖λh‖₂²`. -/
theorem radial_sum (c : Coefficients) :
    ∑ ε, eLpNorm (radial c ε) 2 volume ^ 2 = spectralWeight c ^ 2 := by
  simp only [square_lintegral]
  rw [spectralWeight,square_lintegral,
    ← lintegral_finsetSum _ fun ε _ => (radial_measurable c ε).enorm.pow_const 2]
  refine lintegral_congr fun ξ => ?_
  have he {V : Type} [NormedAddCommGroup V] (x : V) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  rw [sum_sign,radial,radial,component_pos,component_neg,he,he,he,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  have h₁ : (WithLp.toLp 2 (c ξ)).fst = (c ξ).1 := rfl
  have h₂ : (WithLp.toLp 2 (c ξ)).snd = (c ξ).2 := rfl
  rw [norm_smul,mul_pow,WithLp.prod_norm_sq_eq_of_L2,norm_mul,norm_mul,Complex.norm_real,norm_norm,
    h₁,h₂]
  ring

theorem component_add (z w : ℂ × ℂ) (ε : Sign) :
    component (z + w) ε = component z ε + component w ε := by
  simp only [← componentL_apply,map_add]

theorem component_smul (c : ℂ) (z : ℂ × ℂ) (ε : Sign) :
    component (c • z) ε = c * component z ε := by
  unfold component
  split_ifs <;> rfl

end Weights

/-- For `S = 0` and for cylinders over one time all classes vanish. -/
theorem Product.zero_time {S : ℝ} (P : Product S) {B : Set (Point 3)} {t : ℝ}
    (hB : B ⊆ ({t} : Set ℝ) ×ˢ univ) (F : Lp ℂ 2 (P.volumeOn B)) : F = 0 :=
  P.class_zero (measure_mono_null hB (volume_time t univ)) F

namespace AtomData

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X)

theorem radial_le (h : X) (ε : Sign) :
    eLpNorm (radial (D.spectral h) ε) 2 volume ≤ spectralWeight (D.spectral h) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [← radial_sum]
  exact Finset.single_le_sum (f := fun ε => eLpNorm (radial (D.spectral h) ε) 2 volume ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ ε)

theorem radial_lt (h : X) (ε : Sign) : eLpNorm (radial (D.spectral h) ε) 2 volume < ⊤ :=
  ((D.radial_le h ε).trans (D.dominated h)).trans_lt ENNReal.ofReal_lt_top

/-- The cost `b(h) = Σ_σ‖λh_σ‖₂`. -/
def budget : Seminorm ℝ X :=
  Seminorm.of (fun h => ∑ ε, (eLpNorm (radial (D.spectral h) ε) 2 volume).toReal)
    (fun h k => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ε _ => ?_
      rw [← ENNReal.toReal_add (D.radial_lt h ε).ne (D.radial_lt k ε).ne]
      refine ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨D.radial_lt h ε,D.radial_lt k ε⟩).ne ?_
      refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le
        (radial_measurable _ ε).aestronglyMeasurable (radial_measurable _ ε).aestronglyMeasurable
          one_le_two)
      rw [map_add]
      filter_upwards [AEEqFun.coeFn_add (D.spectral h) (D.spectral k)] with ξ hξ
      rw [radial,hξ,Pi.add_apply,Pi.add_apply,component_add,mul_add]
      rfl)
    fun r h => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have he : radial (D.spectral (r • h)) ε =ᵐ[volume] r • radial (D.spectral h) ε := by
        rw [map_smul]
        filter_upwards [AEEqFun.coeFn_smul r (D.spectral h)] with ξ hξ
        rw [radial,hξ,Pi.smul_apply,Pi.smul_apply,← Complex.coe_smul (E := ℂ × ℂ),component_smul,
          radial,Complex.real_smul]
        ring
      rw [eLpNorm_congr_ae he,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm]

theorem budget_apply (h : X) :
    D.budget h = ∑ ε, (eLpNorm (radial (D.spectral h) ε) 2 volume).toReal := rfl

/-- `b(h) ≤ √2‖h‖`. -/
theorem budget_le (h : X) : D.budget h ≤ √2 * ‖h‖ := by
  have hw : (spectralWeight (D.spectral h)).toReal ≤ ‖h‖ :=
    ENNReal.toReal_le_of_le_ofReal (norm_nonneg h) (D.dominated h)
  have hs := congrArg ENNReal.toReal (radial_sum (D.spectral h))
  rw [ENNReal.toReal_sum fun ε _ => (ENNReal.pow_lt_top (D.radial_lt h ε)).ne,
    ENNReal.toReal_pow] at hs
  simp only [ENNReal.toReal_pow] at hs
  rw [sum_sign] at hs
  rw [budget_apply,sum_sign]
  refine (Real.le_sqrt_of_sq_le (y := 2 * ‖h‖ ^ 2) ?_).trans_eq (by
    rw [Real.sqrt_mul zero_le_two,Real.sqrt_sq (norm_nonneg h)])
  have h₂ := pow_le_pow_left₀ ENNReal.toReal_nonneg hw 2
  rw [← hs] at h₂
  exact add_sq_le.trans (mul_le_mul_of_nonneg_left h₂ zero_le_two)

theorem budget_continuous : Continuous D.budget :=
  (LipschitzWith.of_dist_le_mul (K := (√2).toNNReal) fun h k => by
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (abs_sub_map_le_sub D.budget h k).trans (D.budget_le _)).continuous

end AtomData

section Complex

variable {S K : ℝ} {P : Product S} {f : Space → ℂ × ℂ}

theorem smoothPair_smul (hf : SmoothPair f) (c : ℂ) : SmoothPair fun ξ => c • f ξ where
  smooth := hf.smooth.const_smul c
  compact := hf.compact.comp_left (g := fun z : ℂ × ℂ => c • z) (smul_zero c)
  away h := hf.away (closure_mono (Function.support_const_smul_subset c f) h)

theorem halfWave_smul (c : ℂ) (p : Point 3) :
    halfWave P.u (fun ξ => c • f ξ) p = c * halfWave P.u f p := by
  rw [halfWave,halfWave,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [waveIntegral,waveIntegral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [component_smul]
  split_ifs <;> ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]
    (D : AtomData P K X)

/-- In the complex convention the maps on a complex spectral space are complex linear. -/
theorem AtomData.map_smul_complex (hR : D.R = .complex)
    (hs : ∀ (c : ℂ) (h : X), D.spectral (c • h) = c • D.spectral h) (L : ℝ) (i k : Fin 3) (c : ℂ)
    (h : X) : D.first L i (c • h) = c • D.first L i h ∧
      D.second L i k (c • h) = c • D.second L i k h := by
  have ha (f : Space → ℂ × ℂ) (hf : SmoothPair f) :
      EqOn (P.atom D.R fun ξ => c • f ξ) (fun p => c • P.atom D.R f p) (strip 0 S) := fun p _ => by
    rw [hR]
    exact halfWave_smul c p
  have hd {v w : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S))
      (he : EqOn w (fun p => c • v p) (strip 0 S)) (i : Fin 3) :
      EqOn (P.d i w) (fun p => c • P.d i v p) (strip 0 S) := fun p hp =>
    (P.d_congr he hp i).trans (P.d_clm hv hp i ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))
  have hr {h : X} {f : Space → ℂ × ℂ} (he : D.spectral h =ᵐ[volume] f) :
      D.spectral (c • h) =ᵐ[volume] fun ξ => c • f ξ := by
    rw [hs]
    filter_upwards [AEEqFun.coeFn_smul c (D.spectral h),he] with ξ h₁ h₂
    rw [h₁,Pi.smul_apply,h₂]
  have hm {v w : Point 3 → ℂ} (he : EqOn w (fun p => c • v p) (strip 0 S)) :
      w =ᵐ[P.volumeOn (Impulse.cylinder S L)] fun p => c • v p :=
    (P.volumeOn_ac _).ae_le (ae_restrict_of_forall_mem (Impulse.cylinder_measurable S L)
      fun p hp => he (cylinder_strip L hp))
  constructor
  · refine congrFun (Continuous.ext_on D.core_dense ((D.first L i).continuous.comp
      (continuous_const_smul c)) ((D.first L i).continuous.const_smul c) ?_) h
    rintro k ⟨f,hf,he⟩
    refine Lp.ext ((D.first_core L i _ _ (smoothPair_smul hf c) (hr he)).trans ?_)
    refine (hm (hd (P.atom_smooth hf D.R) (ha f hf) i)).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul c (D.first L i k)).symm)
    filter_upwards [D.first_core L i k f hf he] with p hp
    rw [Pi.smul_apply,hp]
  · refine congrFun (Continuous.ext_on D.core_dense ((D.second L i k).continuous.comp
      (continuous_const_smul c)) ((D.second L i k).continuous.const_smul c) ?_) h
    rintro l ⟨f,hf,he⟩
    refine Lp.ext ((D.second_core L i k _ _ (smoothPair_smul hf c) (hr he)).trans ?_)
    refine (hm (hd (P.d_smooth (P.atom_smooth hf D.R) k)
      (hd (P.atom_smooth hf D.R) (ha f hf) k) i)).trans
        (EventuallyEq.trans ?_ (Lp.coeFn_smul c (D.second L i k l)).symm)
    filter_upwards [D.second_core L i k l f hf he] with p hp
    rw [Pi.smul_apply,hp]

end Complex

/-- Definition `st:fm163-1:atom-data`, the properties of the local maps. On every compact cylinder
`J × Q` in the closed slab there are unique bounded extensions of the core derivatives, compatible
with restriction and zero over one time. The second limit is the weak derivative along `e_i` of the
first one, and both are the weak derivatives of every continuous distributional realization. -/
theorem atom_data {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X) (i k : Fin 3) :
    (∀ (a b : ℝ) (Q : Set Space), Icc a b ⊆ Icc 0 S → IsCompact Q →
      (∃! T : X →L[ℝ] Lp ℂ 2 (P.volumeOn (Icc a b ×ˢ Q)), ∀ h f, SmoothPair f →
        D.spectral h =ᵐ[volume] f → T h =ᵐ[P.volumeOn (Icc a b ×ˢ Q)] P.d i (P.atom D.R f)) ∧
      (∃! T : X →L[ℝ] Lp ℂ 2 (P.volumeOn (Icc a b ×ˢ Q)), ∀ h f, SmoothPair f →
        D.spectral h =ᵐ[volume] f →
          T h =ᵐ[P.volumeOn (Icc a b ×ˢ Q)] P.d i (P.d k (P.atom D.R f))) ∧
      ∀ T : X →L[ℝ] Lp ℂ 2 (P.volumeOn (Icc a b ×ˢ Q)), b ≤ a → T = 0) ∧
    (∀ {B B' : Set (Point 3)} (hB : IsCompact B) (hs : B ⊆ strip 0 S) (hB' : IsCompact B')
      (hs' : B' ⊆ strip 0 S) (hr : B ⊆ B'),
        (P.narrow hr).comp (D.firstOn hB' hs' i) = D.firstOn hB hs i ∧
          (P.narrow hr).comp (D.secondOn hB' hs' i k) = D.secondOn hB hs i k) ∧
    (∀ h, along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) (D.dP k h)) =
      ofFunction volume (openStrip 0 S) (D.d₂P i k h)) ∧
    (∀ T : X → 𝓓'(openStrip 0 S, ℂ), (∀ φ, Continuous fun h => T h φ) →
      (∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f →
        T h = ofFunction volume (openStrip 0 S) (P.atom D.R f)) → ∀ h, D.Realizes (T h) h) ∧
    ∀ h, D.budget h ≤ √2 * ‖h‖ := by
  refine ⟨fun a b Q ha hQ => ?_,fun hB hs hB' hs' hr => D.restrict_local hB hs hB' hs' hr i k,
    D.weak_second i k,fun T hT hc => D.realizes hT hc,D.budget_le⟩
  have hu := D.existsUnique_local (isCompact_Icc.prod hQ) (prod_mono ha (subset_univ Q)) i k
  refine ⟨hu.1,hu.2,fun T hb => ContinuousLinearMap.ext fun h => P.zero_time (t := a) ?_ _⟩
  exact prod_mono (fun t ht => le_antisymm (ht.2.trans hb) ht.1) (subset_univ Q)

end Curvature.ProductSlab.FixedPhase
