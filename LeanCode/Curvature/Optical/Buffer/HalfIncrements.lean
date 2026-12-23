import Curvature.Optical.Buffer.HalfSteps

/-!
# The three increments of a scalar family

For `st:a19-half-sector:scalar`. The first increment follows the path of `st:sector:shift` on one
section of `Γ(h)`, the second changes the angle at the endpoint, and the third restores the second
label on a section of ω. The Cauchy--Schwarz and Minkowski inequalities and the face integrals of
the displacement bound each of them by a multiple of `h^{3/2}`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)
open PhaseSlab (sectionArea face)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))

/-- The length of the tangential differential `d_Pf_α`. -/
def tanSize {S Λ : ℝ} (B : BufferSlab S Λ) (f : ℝ × Space → Sphere → ℝ) (α : Sphere)
    (p : ℝ × Space) : ℝ := B.tanLength p α (spatialD f α p)

section Tangent

variable {S Λ : ℝ} (B : BufferSlab S Λ) {f : ℝ × Space → Sphere → ℝ}

theorem tanSize_nonneg (α : Sphere) (p : ℝ × Space) : 0 ≤ tanSize B f α p := Real.sqrt_nonneg _

/-- The derivative along a vector tangent to the section. -/
theorem tangent_le {t : ℝ} (ht : t ∈ Icc 0 S) (α : Sphere) (x w : Space)
    (hw : B.slab.slice (t,x) (B.N (t,x) α) w = 0) :
    |fderiv ℝ (fun x => f (t,x) α) x w| ≤ tanSize B f α (t,x) * B.slab.length (t,x) w :=
  (B.tanLength_spec (p := (t,x)) ht α (spatialD f α (t,x))).1 w
    ((B.slice_symm ht x _ _).trans hw)

theorem tanSize_borel (hS : 0 ≤ S) (hf : SlabScalar S f) (α : Sphere) :
    Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => ‖tanSize B f α p‖ₑ^2) := by
  have h1 := BufferSlab.tanLength_borel (B := B)
    (SlabScalar.restrict_borel (hf.spatial_borel hS α)) α
  exact h1.enorm.pow_const 2

end Tangent

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    {a : AngularBasis θ} {h : ℝ} (hh : 0 < h) {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (D : Displacement Q.toBufferSlab a (H.arc h) h Z) (v : ℝ)
    {f : ℝ × Space → Sphere → ℝ} (hf : SlabScalar S f) {K : ℝ} (hK : 0 ≤ K)

include Q in
theorem width_pos : 0 < shiftWidth Λ I₀ R := by
  rw [shiftWidth]
  linarith [Q.constants_pos.1]

/-- The averaged starting points. -/
def average (a : AngularBasis θ) (v b : ℝ) : Measure ((Icc (0:ℝ) S × R₂) × ℝ) :=
  (Q.start a v).prod (volume.restrict (Icc 0 b))

instance (a : AngularBasis θ) (v b : ℝ) : SigmaFinite (Q.average a v b) := by
  unfold average
  infer_instance

theorem average_ae (a : AngularBasis θ) (v b : ℝ) : ∀ᵐ z ∂Q.average a v b, z.2 ∈ Icc 0 b :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)

include hh D hK

/-- The integral of a Borel function along the displacement, for a bound of its face integrals. -/
theorem average_shift {s : ℝ} (hs : s ∈ Icc 0 h) {F : ℝ × Space → ℝ≥0∞}
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F))
    (hb : ∀ w, ∫⁻ p, F p ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2) :
    ∫⁻ z, F (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) ∂Q.average a v (h^2) ≤
      ENNReal.ofReal (64 * √(shiftWidth Λ I₀ R) * √h * K)^2 := by
  obtain ⟨G,hG,hGF,hGi⟩ := slab_extension Q.toBufferSlab hF
  have h1 := Q.start_shift v H hh D hs hG
  have h2 : ∫⁻ z, F (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) ∂Q.average a v (h^2) =
      ∫⁻ z, G (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) ∂Q.average a v (h^2) :=
    lintegral_congr fun z => (hGF (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) z.1.1.2).symm
  rw [h2]
  refine h1.trans ((mul_le_mul_right (iSup_le fun w => (hGi w _).trans_le (hb w)) _).trans_eq ?_)
  have hc := Q.width_pos.le
  rw [← ENNReal.ofReal_pow hK,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hh.le]
  ring

include hf

/-- The increment along the path at the angle `Γ(h)`. -/
theorem path_increment (hT : ∀ w, ∫⁻ p, ‖tanSize Q.toBufferSlab f (H.arc h) p‖ₑ^2
      ∂face Q.phase w (H.arc h) ≤ ENNReal.ofReal K^2) :
    eLpNorm (fun z => f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) (H.arc h) -
        f (z.1.1.val,Q.chart a (z.1.1.val,(v,z.1.2))) (H.arc h)) 2 (Q.average a v (h^2)) ≤
      ENNReal.ofReal (8320 * √(shiftWidth Λ I₀ R) * (h*√h) * K) := by
  have hS := Q.pos.le
  have hF := tanSize_borel Q.toBufferSlab hS hf (H.arc h)
  obtain ⟨J,hJ⟩ : ∃ J : (Icc (0:ℝ) S × R₂) → ℝ≥0∞, J = fun q => ∫⁻ s in Icc 0 (h^2),
    ‖tanSize Q.toBufferSlab f (H.arc h) (q.1.val,shiftEnd Q.toBufferSlab a Z v (q,s))‖ₑ^2 :=
      ⟨_,rfl⟩
  have h1 (z : (Icc (0:ℝ) S × R₂) × ℝ) (hz : z.2 ∈ Icc 0 (h^2)) :
      ‖f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) (H.arc h) -
        f (z.1.1.val,Q.chart a (z.1.1.val,(v,z.1.2))) (H.arc h)‖ₑ^2 ≤
      ENNReal.ofReal (h^2) * (ENNReal.ofReal (130/h)^2 * J z.1) := by
    obtain ⟨⟨t,y⟩,r⟩ := z
    have ht := t.2
    have h2 := D.path_smooth Q.charts ht v (y 0) (y 1)
    have h3 := (hf.slice_smooth ht (H.arc h)).comp (h2.of_le (by simp))
    have h4 := increment_sq_le h3 hz
    have h5 : Q.targetChart a t.val (v+0) (y 0) (Z t.val v (y 0) (y 1) 0) =
        Q.chart a (t.val,(v,y)) := by
      rw [D.start _ ht,add_zero,BufferSlab.targetChart,plane_eta]
    simp only [Function.comp_apply,h5] at h4
    refine h4.trans (mul_le_mul_right ?_ _)
    rw [hJ,← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun s => ?_
    have h6 : HasDerivAt (fun r => Q.targetChart a t.val (v+r) (y 0) (Z t.val v (y 0) (y 1) r))
      (deriv (fun r => Q.targetChart a t.val (v+r) (y 0) (Z t.val v (y 0) (y 1) r)) s) s :=
      (h2.differentiable (by simp) s).hasDerivAt
    have h7 := ((hf.slice_smooth ht (H.arc h)).differentiable one_ne_zero
      (Q.targetChart a t.val (v+s) (y 0) (Z t.val v (y 0) (y 1) s))).hasFDerivAt.comp_hasDerivAt
        s h6
    have h8 := ((Q.charts.phase_smooth ht (H.arc h)).differentiable (by simp)
      (Q.targetChart a t.val (v+s) (y 0) (Z t.val v (y 0) (y 1) s))).hasFDerivAt.comp_hasDerivAt
        s h6
    have h9 : (fun x => Q.u (t.val,x,H.arc h)) ∘ (fun r => Q.targetChart a t.val (v+r) (y 0)
        (Z t.val v (y 0) (y 1) r)) = fun _ => Q.u (t.val,Q.targetChart a t.val v (y 0) (y 1),
          H.arc h) := funext fun r => D.level t.val ht v (y 0) (y 1) r
    rw [h9] at h8
    have h10 := h8.unique (hasDerivAt_const s _)
    have h11 := tangent_le Q.toBufferSlab (f := f) ht (H.arc h)
      (Q.targetChart a t.val (v+s) (y 0) (Z t.val v (y 0) (y 1) s))
      (deriv (fun r => Q.targetChart a t.val (v+r) (y 0) (Z t.val v (y 0) (y 1) r)) s) (by
        rw [Q.normal_slice ht,h10,mul_zero,neg_zero])
    have h12 := h11.trans (mul_le_mul_of_nonneg_left (D.speed t.val ht v (y 0) (y 1) s)
      (tanSize_nonneg _ _ _))
    rw [← mul_pow]
    refine pow_le_pow_left' ?_ 2
    change ‖deriv ((fun x => f (t.val,x) (H.arc h)) ∘ fun r => Q.targetChart a t.val (v+r) (y 0)
      (Z t.val v (y 0) (y 1) r)) s‖ₑ ≤ _
    rw [h7.deriv,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (tanSize_nonneg _ _ _),mul_comm]
    exact ENNReal.ofReal_le_ofReal h12
  have h2 := slab_along hF time_continuous (D.end_continuous Q.charts v)
  have h3 : ∫⁻ q, J q ∂Q.start a v = ∫⁻ z, ‖tanSize Q.toBufferSlab f (H.arc h)
      (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z)‖ₑ^2 ∂Q.average a v (h^2) := by
    rw [hJ]
    exact (lintegral_prod _ h2.aemeasurable).symm
  have h4 := Q.average_shift H hh D v hK (right_mem_Icc.mpr hh.le) hF hT
  rw [← h3] at h4
  refine norm_le_of_sq ((lintegral_mono_ae (by
    filter_upwards [Q.average_ae a v (h^2)] with z hz using h1 z hz)).trans
      ((lintegral_prod_le _).trans ?_))
  simp only [setLIntegral_const,Real.volume_Icc,sub_zero]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by finiteness)]
  refine (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right h4 _) _) _).trans_eq ?_
  have hc := Q.width_pos.le
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The increment in the angle at the endpoint. -/
theorem angle_increment (hA : ∀ s ∈ Icc 0 h, ∀ w, ∫⁻ p, ‖angularD (f p) (H.arc s)‖ₑ^2
      ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2) :
    eLpNorm (fun z => f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) (H.arc h) -
        f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) θ) 2 (Q.average a v (h^2)) ≤
      ENNReal.ofReal (64 * √(shiftWidth Λ I₀ R) * (h*√h) * K) := by
  have hS := Q.pos.le
  have hc := Q.width_pos.le
  have h1 (z : (Icc (0:ℝ) S × R₂) × ℝ) (s : ℝ) :
      HasDerivAt (fun s => f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) (H.arc s))
        (angularD (f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z)) (H.arc s) (H.basis s 0)) s := by
    have h2 := H.hasDeriv_along (hf.smooth z.1.1.val z.1.1.2)
      (hasDerivAt_const s (shiftEnd Q.toBufferSlab a Z v z))
    rwa [map_zero,zero_add] at h2
  have h2 := curve_norm (X := (Icc (0:ℝ) S × R₂) × ℝ) (E := ℝ) (μ := Q.average a v (h^2)) (a := 0)
    (b := h) (Φ := fun s z => f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) (H.arc s))
    (N := ENNReal.ofReal (64 * √(shiftWidth Λ I₀ R) * √h * K))
    (fun z => H.contDiff_along (hf.smooth z.1.1.val z.1.1.2) contDiff_const)
    (fun s => slab_along (hf.borel (H.arc s)) time_continuous (D.end_continuous Q.charts v))
    (fun s hs => ?_) (σ := fun _ => h) (ρ := fun _ => 0)
    (ae_of_all _ fun _ => right_mem_Icc.mpr hh.le) (ae_of_all _ fun _ => left_mem_Icc.mpr hh.le)
  · rw [H.arc_zero,sub_zero,← ENNReal.ofReal_mul hh.le] at h2
    refine h2.trans_eq (congrArg ENNReal.ofReal ?_)
    ring
  · have h3 : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict
        fun p => ‖angularD (f p) (H.arc s)‖ₑ^2) :=
      (SlabScalar.restrict_borel (g := fun p => ‖angularD (f p) (H.arc s)‖ₑ)
        (hf.angular_borel hS (H.arc s))).pow_const 2
    refine norm_le_of_sq (le_trans (lintegral_mono fun z => ?_)
      (Q.average_shift H hh D v hK hs h3 (hA s hs)))
    refine pow_le_pow_left' ?_ 2
    rw [(h1 z s).deriv]
    refine ((angularD (f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z))
      (H.arc s)).le_opENorm (H.basis s 0)).trans_eq ?_
    rw [← ofReal_norm (H.basis s 0),(H.basis s).orthonormal.1 0,ENNReal.ofReal_one,mul_one]

/-- The increment of the second label on the sections of ω. -/
theorem section_increment (hT : ∀ w, ∫⁻ p, ‖tanSize Q.toBufferSlab f θ p‖ₑ^2
      ∂face Q.phase w θ ≤ ENNReal.ofReal K^2) :
    eLpNorm (fun z => f (z.1.1.val,shiftEnd Q.toBufferSlab a Z v z) θ -
        f (z.1.1.val,Q.chart a (z.1.1.val,(v+z.2,z.1.2))) θ) 2 (Q.average a v (h^2)) ≤
      ENNReal.ofReal (2944 * h^2 * K) := by
  have hS := Q.pos.le
  obtain ⟨G,hG,hGF,hGi⟩ := slab_extension Q.toBufferSlab (tanSize_borel Q.toBufferSlab hS hf θ)
  obtain ⟨d,hd⟩ : ∃ d : (Icc (0:ℝ) S × R₂) × ℝ → ℝ,
    d = fun z => Z z.1.1.val v (z.1.2 0) (z.1.2 1) z.2 - z.1.2 1 := ⟨_,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x : ℝ → (Icc (0:ℝ) S × R₂) × ℝ → Space,
    x = fun σ z => Q.targetChart a z.1.1.val (v+z.2) (z.1.2 0) (z.1.2 1 + σ * d z) := ⟨_,rfl⟩
  have hdc : Continuous d := hd ▸ (D.continuous_label time_continuous continuous_const
    (coord_continuous 0) (coord_continuous 1) continuous_snd).sub (coord_continuous 1)
  have hxc (σ : ℝ) : Continuous (x σ) := hx ▸ targetChart_continuous Q.charts time_continuous
    (continuous_const.add continuous_snd) (coord_continuous 0)
    ((coord_continuous 1).add (continuous_const.mul hdc))
  have hxs (z : (Icc (0:ℝ) S × R₂) × ℝ) (σ : ℝ) : x σ z = Q.chart a (z.1.1.val,
      splitLabel ((v+z.2,z.1.2 0),z.1.2 1 + σ * d z)) := by
    rw [hx,splitLabel_apply]
    rfl
  have h1 (z : (Icc (0:ℝ) S × R₂) × ℝ) (σ : ℝ) : HasDerivAt (fun σ => x σ z)
      (d z • spatialDeriv (Q.chart a) (z.1.1.val,splitLabel ((v+z.2,z.1.2 0),z.1.2 1 + σ * d z))
        (0,e₁)) σ := by
    have h2 : HasDerivAt (fun σ : ℝ => (((v+z.2,z.1.2 0),z.1.2 1 + σ * d z) : (ℝ × ℝ) × ℝ))
        ((0,0),d z) σ :=
      (hasDerivAt_const σ (v+z.2,z.1.2 0)).prodMk
        (((hasDerivAt_id σ).mul_const (d z)).const_add (z.1.2 1) |>.congr_deriv (one_mul _))
    have h3 := (((Q.charts.chart_smooth a).spatial z.1.1.2).differentiable (by simp)
      (splitLabel ((v+z.2,z.1.2 0),z.1.2 1 + σ * d z))).hasFDerivAt.comp_hasDerivAt σ
        (splitLabel.hasFDerivAt.comp_hasDerivAt σ h2)
    have h4 : splitLabel ((0,0),d z) = d z • ((0:ℝ),e₁) := by
      rw [← splitLabel_axis,← map_smul]
      congr 1
      simp
    rw [h4,map_smul] at h3
    exact (funext fun σ => hxs z σ : (fun σ => x σ z) = _) ▸ h3
  have hxC (z : (Icc (0:ℝ) S × R₂) × ℝ) : ContDiff ℝ 1 fun σ => x σ z := by
    rw [funext fun σ => hxs z σ]
    exact (((Q.charts.chart_smooth a).spatial z.1.1.2).comp (splitLabel.contDiff.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const))))).of_le
        (by simp)
  have h2 (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 1) : ∫⁻ z, G (z.1.1.val,x σ z) ∂Q.average a v (h^2) ≤
      ENNReal.ofReal (512 * h^2) * ENNReal.ofReal K^2 := by
    have h3 := Q.start_section v (a := a) (b := h^2) (sq_nonneg h)
      (ζ := fun t r y z => z + σ * (Z t v y z r - z))
      (ζ' := fun t r y z => 1 + σ * (deriv (fun z => Z t v y z r) z - 1))
      ((coord_continuous 1).add (continuous_const.mul (hd ▸ hdc)))
      (fun t ht r => ?_) (fun t ht r y z => ?_) (fun t ht r y z => ?_) hG
    · rw [hx,hd]
      exact h3.trans (mul_le_mul_right (iSup_le fun w => (hGi w _).trans_le (hT w)) _)
    · have h4 : Continuous fun q : ℝ × ℝ => Z t v q.1 q.2 r :=
        (D.contDiff ht).continuous.comp (f := fun q : ℝ × ℝ => (v,q.1,q.2,r)) (by fun_prop)
      exact (continuous_snd.add (continuous_const.mul (h4.sub continuous_snd))).measurable
    · exact (hasDerivAt_id z).add (((D.slope_deriv ht v y z r).sub (hasDerivAt_id z)).const_mul σ)
    · have h4 := (D.slope t ht v y z r).1
      have h5 := mul_le_mul_of_nonneg_left h4 hσ.1
      linarith [hσ.2]
  have h3 (σ : ℝ) (z : (Icc (0:ℝ) S × R₂) × ℝ) (hz : z.2 ∈ Icc 0 (h^2)) :
      ‖deriv (fun σ => f (z.1.1.val,x σ z) θ) σ‖ₑ^2 ≤
        ENNReal.ofReal (128*h)^2 * G (z.1.1.val,x σ z) := by
    have ht := z.1.1.2
    have h4 := ((hf.slice_smooth ht θ).differentiable one_ne_zero
      (x σ z)).hasFDerivAt.comp_hasDerivAt σ (h1 z σ)
    obtain ⟨h5,h6,-⟩ := Q.charts.column ht a (splitLabel ((v+z.2,z.1.2 0),z.1.2 1 + σ * d z))
    rw [← hxs z σ] at h5 h6
    generalize spatialDeriv (Q.chart a) (z.1.1.val,splitLabel ((v+z.2,z.1.2 0),
      z.1.2 1 + σ * d z)) (0,e₁) = Y at h4 h5 h6
    have h7 := tangent_le Q.toBufferSlab (f := f) ht θ (x σ z) (d z • Y) (by
      rw [map_smul,h6,smul_zero])
    rw [PhaseSlab.length_smul (D := Q.slab)] at h7
    have h8 : |d z| ≤ 64*h := by
      rw [hd]
      exact D.close z.1.1.val ht v (z.1.2 0) (z.1.2 1) z.2 hz
    have h9 : |d z| * Q.slab.length (z.1.1.val,x σ z) Y ≤ 128*h :=
      (mul_le_mul h8 h5 (length_nonneg _ _ _) (by positivity)).trans_eq (by ring)
    rw [hGF (z.1.1.val,x σ z) ht,← mul_pow]
    refine pow_le_pow_left' ?_ 2
    change ‖deriv ((fun x => f (z.1.1.val,x) θ) ∘ fun σ => x σ z) σ‖ₑ ≤ _
    rw [h4.deriv,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (tanSize_nonneg _ _ _),mul_comm]
    exact ENNReal.ofReal_le_ofReal (h7.trans (mul_le_mul_of_nonneg_left h9
      (tanSize_nonneg _ _ _)))
  have h4 := curve_norm (X := (Icc (0:ℝ) S × R₂) × ℝ) (E := ℝ) (μ := Q.average a v (h^2)) (a := 0)
    (b := 1) (Φ := fun σ z => f (z.1.1.val,x σ z) θ) (N := ENNReal.ofReal (2944 * h^2 * K))
    (fun z => (hf.slice_smooth z.1.1.2 θ).comp (hxC z))
    (fun σ => slab_along (hf.borel θ) time_continuous (hxc σ)) (fun σ hσ => ?_)
    (σ := fun _ => 1) (ρ := fun _ => 0) (ae_of_all _ fun _ => right_mem_Icc.mpr zero_le_one)
    (ae_of_all _ fun _ => left_mem_Icc.mpr zero_le_one)
  · have h5 (z : (Icc (0:ℝ) S × R₂) × ℝ) : x 1 z = shiftEnd Q.toBufferSlab a Z v z := by
      rw [hx,hd,shiftEnd]
      dsimp only
      rw [one_mul,add_sub_cancel]
    have h6 (z : (Icc (0:ℝ) S × R₂) × ℝ) : x 0 z = Q.chart a (z.1.1.val,(v+z.2,z.1.2)) := by
      rw [hx]
      dsimp only
      rw [zero_mul,add_zero,BufferSlab.targetChart,plane_eta]
    simp only [h5,h6,sub_zero,ENNReal.ofReal_one,one_mul] at h4
    exact h4
  · refine norm_le_of_sq ((lintegral_mono_ae (by
      filter_upwards [Q.average_ae a v (h^2)] with z hz using h3 σ z hz)).trans ?_)
    rw [lintegral_const_mul' _ _ (by finiteness)]
    refine (mul_le_mul_right (h2 σ hσ) _).trans ?_
    rw [← ENNReal.ofReal_pow hK,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (h^2*K)]

end BufferInput
end Curvature.Optical.Buffer
