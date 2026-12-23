import Curvature.ProductSlab.Impulse.FrameMaps
import Curvature.ProductSlab.RadialCap.Derivative

/-!
# First derivatives of the paired half-wave

The last part of Lemma `st:fd161-2:radial-cap`. For graph impulse data the inputs `λ⁻¹h_σ` depend
linearly on h, with norm at most `‖h‖`. On the core the four frame fields of the path are the
classical derivatives of the smooth half-wave, so they equal `Σ_σ M_{Y,j,σ}(λ⁻¹h_σ)`. The core is
dense and both sides are continuous.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W product transform)
open Impulse (FrameField Slab SmoothPair along clamp clamp_of component halfWave
  openCylinder spectralWeight sum_sign)
open Restart.Completed (HomOne arr cov cov_arr differential mulDist ofFunction)
open Sobolev (HasWeakDeriv axis hasWeakDeriv_of_contDiffOn)
open Wave (Point)
open Wave.Normal

/-- A class in `Ḣ¹` with a `C¹` representative has the classical differential. -/
theorem differential_classical {v : HomOne} {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (h : v.value =ᵐ[volume] f) : ∀ᵐ x, differential v x = fderiv ℝ f x := by
  have hc (a : Fin 3) : (fun x => v.gradient x a) =ᵐ[volume] fun x => fderiv ℝ f x (axis a) := by
    have h₁ := (v.weak.2 a).congr (f' := f) (g' := fun x => v.gradient x a)
      (ae_restrict_of_ae h) EventuallyEq.rfl
    have h₂ := hasWeakDeriv_of_contDiffOn (Ω := (⊤ : Opens Space)) (μ := volume)
      (hf.contDiffOn (s := ((⊤ : Opens Space) : Set Space))) (axis a)
    have h₃ := h₁.unique h₂
    rwa [Opens.coe_top,Measure.restrict_univ] at h₃
  filter_upwards [ae_all_iff.mpr hc] with x hx
  have he : v.gradient x = arr (fderiv ℝ f x) := PiLp.ext hx
  rw [differential,he,cov_arr]

/-- The frame field with index `0 ≤ j ≤ 3`. -/
def legField (j : Fin 4) : FrameField := Fin.cases .normal .first j

section Core

variable {S Λ : ℝ} (G : Slab S Λ) {f : Space → ℂ × ℂ} (hf : SmoothPair f)
include hf

theorem legD_halfWave (j : Fin 4) {p : Point 3} (hp : p ∈ strip 0 S) :
    G.product.legD j (halfWave G.u f) p = ∑ ε, G.product.legD j
      (G.product.wave ε fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) p := by
  have hd (ε : Sign) := (G.product.wave_smooth ε (hf.annular ε)).differentiableOn (by simp) p hp
  have hw : halfWave G.u f = fun q => ∑ ε, G.product.wave ε
      (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) q := funext G.product.halfWave_sum
  rw [hw,G.product.legD_eq G.lt j hp (.fun_sum fun ε _ => hd ε),
    fderivWithin_fun_sum (strip_unique G.lt p hp) fun ε _ => hd ε,_root_.sum_apply]
  exact Finset.sum_congr rfl fun ε _ => (G.product.legD_eq G.lt j hp (hd ε)).symm

theorem legD_halfWave_continuous (j : Fin 4) :
    ContinuousOn (G.product.legD j (halfWave G.u f)) (strip 0 S) := by
  have h : ContDiffOn ℝ ∞ (halfWave G.u f) (strip 0 S) := G.product.halfWave_smooth hf
  exact ((h.continuousOn_fderivWithin (strip_unique G.lt) (by simp)).clm_apply
    (G.product.leg_continuous j)).congr fun p hp =>
      G.product.legD_eq G.lt j hp (h.differentiableOn (by simp) p hp)

variable {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] {G} (D : Impulse.Data G η X)

/-- On the core the frame fields of the path are the classical derivatives of the half-wave. -/
theorem core_frame {h : X} (he : D.spectral h =ᵐ[volume] f) (L : ℝ) (j : Fin 4) :
    G.frameMap L (legField j) (D.path h) =ᵐ[G.volumeOn (Impulse.cylinder S L)]
      G.product.legD j (halfWave G.u f) := by
  refine G.ext_slices L (Lp.aestronglyMeasurable _) ?_ ?_
  · exact ((legD_halfWave_continuous G hf j).mono (cylinder_strip L)).aestronglyMeasurable
      (Impulse.cylinder_measurable S L) |>.mono_ac (G.product.volumeOn_ac _)
  · filter_upwards [G.frameMap_slices L (legField j) (D.path h),ae_restrict_mem measurableSet_Icc]
      with t ht hm
    refine ht.trans (ae_restrict_of_ae ?_)
    obtain ⟨h₁,h₂⟩ := D.core_path h f hf he ⟨t,hm⟩
    have hk : clamp G.lt t = ⟨t,hm⟩ := clamp_of G.lt ⟨t,hm⟩
    rw [hk]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h₂
    · have hs : ContDiff ℝ 1 fun x => halfWave G.u f (t,x) := contDiffOn_univ.mp
        (((G.product.halfWave_smooth hf).of_le (by simp)).comp (by fun_prop)
          fun x _ => ⟨hm,mem_univ x⟩)
      filter_upwards [differential_classical hs h₁] with x hx
      exact congrArg (fun T : Space →L[ℝ] ℂ => T (G.e i (t,x))) hx

end Core

section Inputs

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Impulse.Data G η X)

theorem paired_le (h : X) (ε : Sign) :
    eLpNorm (radial (D.spectral h) ε) 2 volume ≤ ENNReal.ofReal ‖h‖ := by
  refine le_trans ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_) (D.dominated h)
  rw [← radial_sum]
  exact Finset.single_le_sum (f := fun ε => eLpNorm (radial (D.spectral h) ε) 2 volume ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ ε)

theorem paired_memLp (h : X) (ε : Sign) : MemLp (radial (D.spectral h) ε) 2 volume :=
  ⟨(radial_measurable _ ε).aestronglyMeasurable,
    (paired_le D h ε).trans_lt ENNReal.ofReal_lt_top⟩

/-- The input `λ⁻¹h_σ` in W, with stored class `λh_σ`. -/
def pairedInput (ε : Sign) : X →L[ℂ] W :=
  W.store.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (LinearMap.mkContinuous
    { toFun := fun h => (paired_memLp D h ε).toLp _
      map_add' := fun h k => by
        rw [← MemLp.toLp_add,MemLp.toLp_eq_toLp_iff,map_add]
        filter_upwards [AEEqFun.coeFn_add (D.spectral h) (D.spectral k)] with ξ hξ
        rw [radial,hξ,Pi.add_apply,component_add,mul_add]
        rfl
      map_smul' := fun c h => by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul,MemLp.toLp_eq_toLp_iff,map_smul]
        filter_upwards [AEEqFun.coeFn_smul c (D.spectral h)] with ξ hξ
        rw [radial,hξ,Pi.smul_apply,component_smul,Pi.smul_apply,radial,smul_eq_mul]
        ring } 1 fun h => by
    change ‖(paired_memLp D h ε).toLp _‖ ≤ _
    rw [Lp.norm_toLp,one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg h) (paired_le D h ε))

theorem pairedInput_norm (h : X) (ε : Sign) : ‖pairedInput D ε h‖ =
    (eLpNorm (radial (D.spectral h) ε) 2 volume).toReal :=
  (W.store.symm.norm_map _).trans (Lp.norm_toLp _ (paired_memLp D h ε))

theorem pairedInput_le (h : X) (ε : Sign) : ‖pairedInput D ε h‖ ≤ ‖h‖ := by
  rw [pairedInput_norm]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg h) (paired_le D h ε)

theorem pairedInput_rep (h : X) (ε : Sign) : (pairedInput D ε h).rep =ᵐ[volume]
    fun ξ => (‖ξ‖:ℂ)⁻¹ * component (D.spectral h ξ) ε := by
  refine (W.rep_iff _ _).mpr ((MemLp.coeFn_toLp (paired_memLp D h ε)).trans
    (.of_forall fun ξ => ?_))
  change (‖ξ‖:ℂ) * _ = ‖ξ‖ ^ 2 • ((‖ξ‖:ℂ)⁻¹ * _)
  by_cases hξ : (‖ξ‖:ℂ) = 0
  · rw [hξ,zero_mul,inv_zero,zero_mul,smul_zero]
  · rw [Complex.real_smul]
    push_cast
    field_simp

/-- The splitting `e_jPh = Σ_σ M_{Y,j,σ}(λ⁻¹h_σ)` for `0 ≤ j ≤ 3` and every h. -/
theorem frame_paired (H : G.product.Eikonal) (L : ℝ) (j : Fin 4) (h : X) :
    G.frameMap L (legField j) (D.path h) = ∑ ε, H.capIntegral ε L j (pairedInput D ε h) := by
  have h₁ : Continuous fun h => G.frameMap L (legField j) (D.path h) :=
    (G.frameMap L (legField j)).continuous.comp (D.orbits.orbit G.lt).continuous
  have h₂ : Continuous fun h => ∑ ε, H.capIntegral ε L j (pairedInput D ε h) :=
    continuous_finsetSum _ fun ε _ =>
      (H.capIntegral ε L j).continuous.comp (pairedInput D ε).continuous
  refine congrFun (h₁.ext_on D.core_dense h₂ fun h ⟨f,hf,he⟩ => Lp.ext ?_) h
  have hw (ε : Sign) : (pairedInput D ε h).rep =ᵐ[volume]
      fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε := by
    filter_upwards [pairedInput_rep D h ε,he] with ξ k₁ k₂
    rw [k₁,k₂]
  have hm : ∀ᵐ p ∂G.product.volumeOn (Impulse.cylinder S L), p ∈ Impulse.cylinder S L :=
    (G.product.volumeOn_ac _).ae_le (ae_restrict_mem (Impulse.cylinder_measurable S L))
  rw [sum_sign]
  filter_upwards [core_frame hf D he L j,hm,
    H.wave_derivative L j ⟨1,.inr rfl⟩ (hf.annular _) (hw _),
    H.wave_derivative L j ⟨-1,.inl rfl⟩ (hf.annular _) (hw _),
    Lp.coeFn_add (H.capIntegral ⟨1,.inr rfl⟩ L j (pairedInput D ⟨1,.inr rfl⟩ h))
      (H.capIntegral ⟨-1,.inl rfl⟩ L j (pairedInput D ⟨-1,.inl rfl⟩ h))] with p k₁ k₂ k₃ k₄ k₅
  rw [k₁,legD_halfWave G hf j (cylinder_strip L k₂),sum_sign,k₃,k₄]
  exact k₅.symm

end Inputs

end Curvature.ProductSlab.FixedPhase
