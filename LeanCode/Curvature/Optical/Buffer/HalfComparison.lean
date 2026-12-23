import Curvature.Optical.Buffer.HalfOrder
import Curvature.Optical.RayVariation.Construction

/-!
# The half-order comparison for a prepared buffer

Lemma `st:a19-half-sector:scalar` in the target caps of a prepared buffer. The family is only
defined for the angles in an open set which contains the arc. An angular cutoff which is one near
the arc extends it to all angles without a change of its values and derivatives on the arc.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open NormalData (Model)
open NormalizedPhase (AngularBasis SmoothAngles)
open PhaseSlab (sectionArea face)

section Cutoff

/-- An angular cutoff which is one near a compact set and supported in an open set. -/
theorem angular_cutoff {E O : Set Sphere} (hE : IsCompact E) (hO : IsOpen O) (h : E ⊆ O) :
    ∃ χ : Sphere → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ χ ∧ (∀ α ∈ E, ∀ᶠ β in 𝓝 α, χ β = 1) ∧
      tsupport χ ⊆ O := by
  obtain ⟨L,hL,h1,h2⟩ := exists_compact_between hE hO h
  obtain ⟨χ,h3,h4,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2) (n := ⊤)
    hE.isClosed h1
  refine ⟨χ,χ.contMDiff,fun α hα => (eventually_nhdsSet_iff_forall.mp h3) α hα,
    (closure_minimal (fun α hα => ?_) hL.isClosed).trans h2⟩
  by_contra h5
  exact hα (h4 α h5)

variable {I : Set ℝ} {O : Set Sphere} {χ : Sphere → ℝ}

/-- The product with an angular cutoff extends a family to all angles. -/
theorem cutoff_family {f : ℝ × Space × Sphere → ℝ} (hf : SmoothAngles I O f)
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ O) :
    SmoothAngles I univ fun z => χ z.2.2 * f z := by
  have h1 : SmoothAngles I O fun z : ℝ × Space × Sphere => χ z.2.2 := by
    intro ξ hξ t ht x θ hθ _
    refine ⟨univ ×ˢ (univ ×ˢ ξ.target),fun z => χ (ξ.symm z.2.2),
      isOpen_univ.prod (isOpen_univ.prod ξ.open_target),⟨mem_univ _,mem_univ _,ξ.map_source hθ⟩,
      ?_,.rfl⟩
    have h2 : ContDiffOn ℝ ∞ (χ ∘ ξ.symm) ξ.target :=
      (hχ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hξ)).contDiffOn
    exact h2.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun z hz => hz.2.2
  have h2 : SmoothAngles I (tsupport χ)ᶜ fun z : ℝ × Space × Sphere => χ z.2.2 * f z := by
    refine SmoothAngles.congr (f := fun _ => 0) (isClosed_tsupport χ).isOpen_compl
      (fun ξ hξ t ht x θ hθ _ => ⟨univ,_,isOpen_univ,mem_univ _,contDiffOn_const,.rfl⟩)
      fun t ht x θ hθ => ?_
    change χ θ * f (t,x,θ) = 0
    rw [image_eq_zero_of_notMem_tsupport hθ,zero_mul]
  have h3 : SmoothAngles I O fun z : ℝ × Space × Sphere => χ z.2.2 * f z :=
    (h1.pair hf).map (a := fun q : ℝ × ℝ => q.1 * q.2) contDiff_mul
  intro ξ hξ t ht x θ hθ _
  by_cases h4 : θ ∈ tsupport χ
  · exact h3 ξ hξ t ht x θ hθ (hs h4)
  · exact h2 ξ hξ t ht x θ hθ h4

/-- A family which is smooth on the slab for all angles is a scalar family. -/
theorem scalar_of_angles {S : ℝ} {f : ℝ × Space × Sphere → ℝ}
    (hf : SmoothAngles (Icc 0 S) univ f) : SlabScalar S fun p α => f (p.1,p.2,α) where
  borel α := (continuousOn_iff_continuous_restrict.mp
    (hf.fixed (mem_univ α)).smooth.continuousOn).measurable
  smooth t ht := ((NormalData.param_iff_angles.mpr hf).spatial_prod ht).of_le (by simp)

end Cutoff

/-- The constant `C_R` of `st:a19-half-sector:scalar`. -/
def halfConst (Λ I₀ R : ℝ) : ℝ := 64 * stepConst Λ I₀ R

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {S h₀ η I₀ δ : ℝ} {ν θ : Sphere}

/-- The comparison for a family on the slab and all angles. -/
theorem BufferInput.half_comparison {Λ C R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R)
    (H : ShortPair θ ν) (hd : ‖θ.val - ν.val‖ ≤ BufferSlab.angleConst 2 Λ I₀ (3*R))
    {f : ℝ × Space → Sphere → ℝ} (hf : SlabScalar S f) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ s ∈ Icc 0 (roundAngle θ ν), ∀ w,
      Q.regionNorm univ w (H.arc s) (tanSize Q.toBufferSlab f (H.arc s)) +
        Q.regionNorm univ w (H.arc s) (fun p => angularD (f p) (H.arc s)) ≤ ENNReal.ofReal K)
    (v : ℝ) :
    Q.regionNorm (Icc 0 S ×ˢ closedBall (0:Space) (3*R)) v θ (fun p => f p ν - f p θ) ≤
      ENNReal.ofReal (32 * stepConst Λ I₀ R * K * √(roundAngle θ ν)) := by
  obtain ⟨a,ha⟩ := exists_targetBasis fun _ => H
  have h1 (s : ℝ) (hs : s ∈ Icc 0 (roundAngle θ ν)) (w : ℝ) :
      ∫⁻ p, ‖tanSize Q.toBufferSlab f (H.arc s) p‖ₑ^2 ∂face Q.phase w (H.arc s) ≤
        ENNReal.ofReal K^2 := by
    have h2 := pow_le_pow_left' ((le_add_of_nonneg_right zero_le).trans (hD s hs w)) 2
    rwa [BufferSlab.regionNorm,Measure.restrict_univ,norm_sq] at h2
  have h2 (s : ℝ) (hs : s ∈ Icc 0 (roundAngle θ ν)) (w : ℝ) :
      ∫⁻ p, ‖angularD (f p) (H.arc s)‖ₑ^2 ∂face Q.phase w (H.arc s) ≤ ENNReal.ofReal K^2 := by
    have h3 := pow_le_pow_left' ((le_add_of_nonneg_left zero_le).trans (hD s hs w)) 2
    rwa [BufferSlab.regionNorm,Measure.restrict_univ,norm_sq] at h3
  have h3 := Q.dyadic_limit H v hf hK hd ((targetBasis_iff H a).mp ha) h1 h2
  refine (Q.region_start v (a := a) hf ν θ).trans ((mul_le_mul_right h3 _).trans_eq ?_)
  have h4 := ENNReal.ofReal_mul (p := 2) (q := 16 * stepConst Λ I₀ R * K * √(roundAngle θ ν))
    zero_le_two
  rw [ENNReal.ofReal_ofNat] at h4
  rw [← h4]
  congr 1
  ring

/-- **Lemma `st:a19-half-sector:scalar`.** The family `f(t,x,α)` is smooth through the time caps on
the slab times an open set of angles containing the arc from ω to ν. The constant depends only on
the preparation and on `I₀`. -/
theorem PreparedBuffer.half_order (D : PreparedBuffer P S h₀ η I₀) (T : TargetCap P I₀ δ ν θ)
    {O : Set Sphere} (hO : IsOpen O) (hΓ : ∀ s ∈ Icc 0 (roundAngle θ ν), targetArc θ ν s ∈ O)
    {f : ℝ × Space × Sphere → ℝ} (hf : SmoothAngles (Icc 0 S) O f) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ w, ∀ s ∈ Icc 0 (roundAngle θ ν),
      D.regionNorm univ w (targetArc θ ν s) (fun p => D.tanLength p (targetArc θ ν s)
          (fderiv ℝ (fun x => f (p.1,x,targetArc θ ν s)) p.2)) +
        D.regionNorm univ w (targetArc θ ν s) (fun p =>
          angularD (fun α => f (p.1,p.2,α)) (targetArc θ ν s)) ≤ ENNReal.ofReal K) :
    ⨆ v, D.regionNorm (Icc 0 S ×ˢ closedBall (0:Space) (3*P.R)) v θ
        (fun p => f (p.1,p.2,ν) - f (p.1,p.2,θ)) ≤
      ENNReal.ofReal (halfConst P.par.Λ I₀ P.R * K * √δ) := by
  obtain ⟨-,h1,-,-,-,h2,-⟩ := D.cap_arc T
  refine iSup_le fun v => ?_
  rcases eq_or_ne θ ν with h3 | h3
  · subst h3
    simp only [sub_self,BufferSlab.regionNorm]
    exact (eLpNorm_zero (ε := ℝ)).trans_le zero_le
  have H := h1 h3
  rw [targetArc_eq H] at hΓ hD
  have hE : IsCompact (H.arc '' Icc 0 (roundAngle θ ν)) :=
    isCompact_Icc.image (continuous_induced_rng.mpr H.arc_smooth.continuous)
  obtain ⟨χ,hχ,h4,h5⟩ := angular_cutoff hE hO (image_subset_iff.mpr hΓ)
  have h6 := scalar_of_angles (cutoff_family hf hχ h5)
  have h7 (s : ℝ) (hs : s ∈ Icc 0 (roundAngle θ ν)) := h4 (H.arc s) (mem_image_of_mem _ hs)
  have h8 (s : ℝ) (hs : s ∈ Icc 0 (roundAngle θ ν)) (p : ℝ × Space) :
      χ (H.arc s) * f (p.1,p.2,H.arc s) = f (p.1,p.2,H.arc s) := by
    rw [(h7 s hs).self_of_nhds,one_mul]
  have h9 := D.input.half_comparison H (T.mem.trans T.le) h6 hK (fun s hs w => ?_) v
  · have h10 := h8 0 (left_mem_Icc.mpr H.angle.1.le)
    have h11 := h8 _ (right_mem_Icc.mpr H.angle.1.le)
    rw [H.arc_zero] at h10
    rw [H.arc_end] at h11
    simp only [h10,h11] at h9
    refine h9.trans (ENNReal.ofReal_le_ofReal ?_)
    have h12 : √(roundAngle θ ν) ≤ 2 * √δ := by
      rw [show 2 * √δ = √(2^2*δ) by
        rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [h2.1,Real.pi_lt_d2,T.pos])
    have h13 := mul_nonneg (BufferInput.stepConst_nonneg (Λ := P.par.Λ) (I₀ := I₀) (R := P.R)) hK
    rw [halfConst]
    nlinarith [mul_le_mul_of_nonneg_left h12 h13]
  · refine (add_le_add (le_of_eq ?_) (le_of_eq ?_)).trans (hD w s hs)
    · refine congrArg (D.regionNorm univ w (H.arc s)) (funext fun p => ?_)
      change D.tanLength p (H.arc s) (fderiv ℝ (fun x => χ (H.arc s) * f (p.1,x,H.arc s)) p.2) = _
      rw [(h7 s hs).self_of_nhds]
      simp only [one_mul]
    · refine congrArg (D.regionNorm univ w (H.arc s)) (funext fun p => ?_)
      have h10 : (fun α => χ α * f (p.1,p.2,α)) =ᶠ[𝓝 (H.arc s)] fun α => f (p.1,p.2,α) := by
        filter_upwards [h7 s hs] with α hα
        rw [hα,one_mul]
      change angularD (fun α => χ α * f (p.1,p.2,α)) (H.arc s) = _
      rw [angularD,angularD,h10.mfderiv_eq]

end Curvature.Optical.Buffer
