import Curvature.Strategy.Provisional.Ordinary.FixedCharts
import Curvature.Strategy.Provisional.Ordinary.LapseBounds

/-!
# The chart families of the lapse estimates on the faces of a prefix

For `st:fd152-2:lapse`. A transported chart gives a chart family of the lapse data on every closed
subinterval `[s₀,s₁]` of `[0,S]`. Its section at time t is the surface `P_t = {v_σ(t,·,ω) = c}` with
the induced area `dA_t`, its flux measure is `n dt dA_t` on the face over `[s₀,s₁]`, and its lengths
are the lengths of the full leaf tensors.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (lapseExt lapseExt_measurable space)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- The measure `n dt dA_t` of the face `{v_σ = v}` over a closed interval of times. -/
theorem lintegral_faceInterval (T : Dispersive.Rays.TransportedDatum S) (σ : Sign) (θ : Sphere)
    (v : ℝ) {s₀ s₁ : ℝ} (h₀ : 0 ≤ s₀) (h₁ : s₁ ≤ S) {f : Event → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(faceMeasure T σ θ v S).restrict (Icc s₀ s₁ ×ˢ univ) =
      ∫⁻ t in Icc s₀ s₁, ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x) ∂faceArea T σ θ v t := by
  have hA : MeasurableSet (Icc s₀ s₁ ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  rw [← lintegral_indicator hA,lintegral_faceMeasure T σ θ v le_rfl (hf.indicator hA)]
  have he : ∀ t, ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) *
      (Icc s₀ s₁ ×ˢ (univ : Set Space)).indicator f (t,x) ∂faceArea T σ θ v t =
      (Icc s₀ s₁).indicator (fun t => ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x)
        ∂faceArea T σ θ v t) t := by
    intro t
    by_cases h : t ∈ Icc s₀ s₁
    · rw [indicator_of_mem h]
      refine lintegral_congr fun x => ?_
      rw [indicator_of_mem (show (t,x) ∈ Icc s₀ s₁ ×ˢ (univ : Set Space) from ⟨h,mem_univ _⟩)]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [indicator_of_notMem (fun hx => h hx.1),mul_zero]
  simp only [he]
  rw [setLIntegral_indicator measurableSet_Icc,inter_eq_left.mpr (Icc_subset_Icc h₀ h₁)]

namespace Inputs

variable (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hm : (1 + 2 * √2) * z.m ≤ a) {σ : Sign} {θ : Sphere}

include I in
theorem full_interval : S ∈ Ioc 0 S := ⟨I.length,le_rfl⟩

section Family
variable (ht : a ≤ Lapse.provisionalThreshold Λ) (C : FaceChart I.transported σ θ)
    (Φ : ℝ → FaceLabels ≃ₘ[ℝ] Space) (hΦ : ∀ q, C.X q = Φ q.1 q.2) {K₀ K : ℝ}
    (hC : C.Comparison K₀) (h1 : 1 ≤ K₀) (hK : K₀ ≤ K) (v : ℝ) {t : ℝ}

/-- The section metric of the fixed-face charts is the section metric `γ` of the chart. -/
theorem fixedCharts_matrix {s : ℝ} (hs' : s ∈ Ioc 0 S) (hr : t ∈ Icc 0 s) (y : R₂) :
    (((I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK).plane v hs').P t).matrix y =
      C.sectionMatrix (t,(v,y)) := by
  set F := I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK with hF
  have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
    EuclideanSpace.basisFun_apply ..
  have hX : (fun x => C.X (t,x)) = Φ t := funext fun x => hΦ (t,x)
  have hD : spatialDeriv C.X (t,(v,y)) = fderiv ℝ (Φ t) (v,y) :=
    congrArg (fun f => fderiv ℝ f (v,y)) hX
  refine Matrix.ext fun i j => ?_
  change (F.sections v hs' t).g y (Sobolev.axis i) (Sobolev.axis j) =
    C.metric (t,(v,y)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i)
      (0,EuclideanSpace.basisFun (Fin 2) ℝ j)
  rw [F.sections_eq v hs' hr,F.gamma_apply,hb,hb,C.metric_apply,hD,hΦ]
  rfl

theorem fixedCharts_density {s : ℝ} (hs' : s ∈ Ioc 0 S) (hr : t ∈ Icc 0 s) (y : R₂) :
    (((I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK).plane v hs').P t).ρ y =
      C.density (t,(v,y)) :=
  congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => √M.det)
    (I.fixedCharts_matrix hc ha hm ht C Φ hΦ hC h1 hK v hs' hr y)

/-- The sections of the fixed-face charts carry the area `dA_t`. -/
theorem fixedCharts_area {s : ℝ} (hs' : s ∈ Ioc 0 S) (hr : t ∈ Icc 0 s) :
    ((I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK).chartFamily hs').area v t =
      faceArea I.transported σ θ v t := by
  rw [FixedFace.Charts.family_area _ v hs' hr,C.section_area ⟨hr.1,hr.2.trans hs'.2⟩ v]
  have h₁ : (fun y : R₂ => (I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK).Φ t (v,y)) =
      fun y => C.X (t,(v,y)) := funext fun y => (hΦ (t,(v,y))).symm
  rw [h₁]
  refine congrArg (fun J => (volume.withDensity J).map fun y : R₂ => C.X (t,(v,y))) ?_
  exact funext fun y => congrArg ENNReal.ofReal
    (I.fixedCharts_density hc ha hm ht C Φ hΦ hC h1 hK v hs' hr y)

variable {s₀ s₁ : ℝ} (h₀ : 0 ≤ s₀) (h : s₀ ≤ s₁) (h₁ : s₁ ≤ S)

/-- The chart family of a transported chart over a closed interval `[s₀,s₁] ⊆ [0,S]`. -/
def family : (I.lapseData hc ha hm).ChartFamily K s₀ s₁ :=
  ((I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK).chartFamily I.full_interval).restrict h₀ h h₁

theorem family_area (hr : t ∈ Icc s₀ s₁) :
    (I.family hc ha hm ht C Φ hΦ hC h1 hK h₀ h h₁).area v t = faceArea I.transported σ θ v t :=
  I.fixedCharts_area hc ha hm ht C Φ hΦ hC h1 hK v I.full_interval ⟨h₀.trans hr.1,hr.2.trans h₁⟩

/-- The three norms on a section are the norms of the lapse bounds. -/
theorem family_section (hr : t ∈ Icc s₀ s₁) :
    (I.family hc ha hm ht C Φ hΦ hC h1 hK h₀ h h₁).sectionSize v t =
      lapseSection I.toGeometry σ θ v t := by
  have ht' : t ∈ Icc 0 S := ⟨h₀.trans hr.1,hr.2.trans h₁⟩
  have e₁ : (fun x => (I.lapseData hc ha hm).gradientLength (I.lapseData hc ha hm).n (t,x)) =
      fun x => len (I.ds I.n) (t,x) := (Lapse.Data.gradientLength_eq _ ht').trans
    (funext fun x => I.toFramed.differential_len I.toFramed.lapse_smooth ht' x)
  have e₂ : (fun x => (I.lapseData hc ha hm).hessianLength (I.lapseData hc ha hm).n (t,x)) =
      fun x => hessianSize I.toFramed I.n (t,x) := (Lapse.Data.hessianLength_eq _ ht').trans
    (funext fun x => I.toFramed.hessian_len I.toFramed.lapse_smooth ht' x)
  rw [Lapse.Data.ChartFamily.sectionSize,I.family_area hc ha hm ht C Φ hΦ hC h1 hK v h₀ h h₁ hr,
    e₁,e₂]
  rfl

/-- The flux measure of the chart family is `n dt dA_t` on the face over the interval. -/
theorem family_flux : (I.family hc ha hm ht C Φ hΦ hC h1 hK h₀ h h₁).flux v =
    (faceMeasure I.transported σ θ v S).restrict (Icc s₀ s₁ ×ˢ univ) := by
  set F := I.family hc ha hm ht C Φ hΦ hC h1 hK h₀ h h₁ with hF
  have he : ∀ q ∈ (Icc s₀ s₁ ×ˢ univ : Set Event),
      ENNReal.ofReal ((I.lapseData hc ha hm).n q) = lapseExt I.transported.slab q :=
    fun q hq => congrArg ENNReal.ofReal (indicator_of_mem
      (show q ∈ space (Time.Domain.closedInterval I.transported.pos) Space from
        ⟨⟨h₀.trans hq.1.1,hq.1.2.trans h₁⟩,mem_univ _⟩) _).symm
  have h₂ : F.flux v = (F.sheet v).withDensity (lapseExt I.transported.slab) :=
    withDensity_congr_ae ((F.sheet_mem v).mono he)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [h₂,lintegral_withDensity_eq_lintegral_mul _ (lapseExt_measurable _) hf,
    F.sheet_lintegral v ((lapseExt_measurable _).mul hf),
    lintegral_faceInterval I.transported σ θ v h₀ h₁ hf]
  refine setLIntegral_congr_fun measurableSet_Icc fun t hr => ?_
  rw [hF,I.family_area hc ha hm ht C Φ hΦ hC h1 hK v h₀ h h₁ hr]
  refine lintegral_congr fun x => ?_
  exact congrArg (· * f (t,x)) (he (t,x) ⟨hr,mem_univ _⟩).symm

/-- The length of `∇(Tn)` on the flux measure. -/
theorem family_rate : eLpNorm ((I.lapseData hc ha hm).gradientLength
      ((I.lapseData hc ha hm).dT (I.lapseData hc ha hm).n)) 2
        ((I.family hc ha hm ht C Φ hΦ hC h1 hK h₀ h h₁).flux v) =
    eLpNorm (len (I.ds (I.dT I.n))) 2
      ((faceMeasure I.transported σ θ v S).restrict (Icc s₀ s₁ ×ˢ univ)) := by
  rw [I.family_flux hc ha hm ht C Φ hΦ hC h1 hK v h₀ h h₁]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod .univ)] with q hq
  have ht' : q.1 ∈ Icc 0 S := ⟨h₀.trans hq.1.1,hq.1.2.trans h₁⟩
  refine (congrFun (Lapse.Data.gradientLength_eq (I.lapseData hc ha hm)
    (f := (I.lapseData hc ha hm).dT (I.lapseData hc ha hm).n) ht') q.2).trans ?_
  exact I.toFramed.differential_len (I.toFramed.dT_smooth I.toFramed.lapse_smooth) ht' q.2

end Family
end Inputs
end Curvature.Strategy.Provisional
