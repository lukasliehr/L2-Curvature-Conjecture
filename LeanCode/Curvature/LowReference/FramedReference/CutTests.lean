import Curvature.LowReference.TimeWindow.TrialValues

/-!
# Scalar tests on a prefix of a restricted slab

For `st:a30-framed-reference:windows`. For `0 < r ≤ s` the prefix `[0,r]` of the restriction of a
slab to `[0,s]` and the prefix `[0,r]` of the slab itself have the same points. The identification
preserves the metric, the frame, the fixed faces and the measures. Smooth tests on the two prefixes
correspond, with the same norms, so the scalar premise has the same test class and the same
admissible constants. The tests do not have to extend past s.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.FramedReference

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open DivCurl (arrayNorm)
open Harmonic (X)
open Strategy (Pair Phases Sign Slab)
open TimeWindow

local notation "A₄" => 𝓡∂ 4

universe u

section Maps

variable (S : Slab.{u}) {r s : ℝ} (h : 0 < r) (hr : r ≤ s) (hs : s ≤ S.τ)

/-- A point of the prefix `[0,r]` as a point of the prefix `[0,r]` of the restriction to `[0,s]`. -/
def twice : (S.restrict h (hr.trans hs)).M → ((S.restrict (h.trans_le hr) hs).restrict h hr).M :=
  fun p => ⟨between S h hr hs p,p.property⟩

/-- The inverse identification. -/
def once : ((S.restrict (h.trans_le hr) hs).restrict h hr).M → (S.restrict h (hr.trans hs)).M :=
  fun q => ⟨S.inc (h.trans_le hr) hs ((S.restrict (h.trans_le hr) hs).inc h hr q),q.property⟩

theorem twice_once (q : ((S.restrict (h.trans_le hr) hs).restrict h hr).M) :
    twice S h hr hs (once S h hr hs q) = q := rfl

theorem once_twice (p : (S.restrict h (hr.trans hs)).M) :
    once S h hr hs (twice S h hr hs p) = p := rfl

theorem inc_twice : (S.restrict (h.trans_le hr) hs).inc h hr ∘ twice S h hr hs =
    between S h hr hs := rfl

theorem twice_smooth : ContMDiff A₄ A₄ ∞ (twice S h hr hs) :=
  ((S.restrict (h.trans_le hr) hs).cutting h hr).corestrict (f := twice S h hr hs) le_rfl
    (between_smooth S h hr hs)

theorem once_extensions : HasChartExtensions A₄ A₄ (once S h hr hs) :=
  corestrict_extensions (S.cutting h (hr.trans hs)) ((S.inc_extensions (h.trans_le hr) hs).comp
    ((S.restrict (h.trans_le hr) hs).inc_extensions h hr))

theorem twice_chain (p : (S.restrict h (hr.trans hs)).M) :
    mfderiv A₄ A₄ (between S h hr hs) p =
      (mfderiv A₄ A₄ ((S.restrict (h.trans_le hr) hs).inc h hr) (twice S h hr hs p)).comp
        (mfderiv A₄ A₄ (twice S h hr hs) p) :=
  mfderiv_comp p (((S.restrict (h.trans_le hr) hs).inc_smooth h hr).mdifferentiable (by simp) _)
    ((twice_smooth S h hr hs).mdifferentiable (by simp) p)

theorem twice_etale : ProductSlab.Etale A₄ A₄ (twice S h hr hs) where
  dim := rfl
  smooth := twice_smooth S h hr hs
  extensions := corestrict_extensions ((S.restrict (h.trans_le hr) hs).cutting h hr)
    (between_etale S h hr hs).extensions
  invertible p := by
    obtain ⟨e,he⟩ := ((S.restrict (h.trans_le hr) hs).cutting h hr).invertible (twice S h hr hs p)
    obtain ⟨f,hf⟩ := (between_etale S h hr hs).invertible p
    refine ⟨f.trans e.symm,ContinuousLinearMap.ext fun v => ?_⟩
    have h₀ := DFunLike.congr_fun (twice_chain S h hr hs p) v
    have h₁ : f v = e (mfderiv A₄ A₄ (twice S h hr hs) p v) :=
      (DFunLike.congr_fun hf v).trans (h₀.trans (DFunLike.congr_fun he _).symm)
    exact (congrArg e.symm h₁).trans (e.symm_apply_apply _)

theorem twice_metric : (S.restrict h (hr.trans hs)).g =
    inducedField A₄ A₄ (twice S h hr hs) ((S.restrict (h.trans_le hr) hs).restrict h hr).g := by
  refine (between_metric S h hr hs).trans (funext fun p => ?_)
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inducedField_apply,inducedField_apply,(S.restrict (h.trans_le hr) hs).inc_metric h hr,
    twice_chain S h hr hs p]
  rfl

theorem twice_frame (μ : Fin 4) (p : (S.restrict h (hr.trans hs)).M) :
    mfderiv A₄ A₄ (twice S h hr hs) p ((S.restrict h (hr.trans hs)).e μ p) =
      ((S.restrict (h.trans_le hr) hs).restrict h hr).e μ (twice S h hr hs p) := by
  refine (((S.restrict (h.trans_le hr) hs).cutting h hr).invertible
    (twice S h hr hs p)).injective ?_
  refine Eq.trans ?_ ((S.restrict (h.trans_le hr) hs).inc_frame h hr μ (twice S h hr hs p)).symm
  refine Eq.trans ?_ (between_frame S h hr hs μ p)
  exact (DFunLike.congr_fun (twice_chain S h hr hs p) _).symm

variable {S} {φ : ((S.restrict (h.trans_le hr) hs).restrict h hr).M → ℝ}

theorem twice_d (hφ : SmoothScalar A₄ φ) (μ : Fin 4) (p : (S.restrict h (hr.trans hs)).M) :
    (S.restrict h (hr.trans hs)).d μ (φ ∘ twice S h hr hs) p =
      ((S.restrict (h.trans_le hr) hs).restrict h hr).d μ φ (twice S h hr hs p) := by
  refine ((twice_etale S h hr hs).deriv hφ.mdifferentiable p _).trans ?_
  rw [twice_frame S h hr hs]
  rfl

theorem twice_A (a : Fin 3 × Pair) (p : (S.restrict h (hr.trans hs)).M) :
    (S.restrict h (hr.trans hs)).A a p =
      ((S.restrict (h.trans_le hr) hs).restrict h hr).A a (twice S h hr hs p) :=
  (between_A h hr hs a p).trans
    (congrFun ((S.restrict (h.trans_le hr) hs).restrict_A h hr a) (twice S h hr hs p)).symm

theorem twice_gradLength (hφ : SmoothScalar A₄ φ) :
    gradLength h (hr.trans hs) (φ ∘ twice S h hr hs) = gradLength h hr φ ∘ twice S h hr hs :=
  funext fun p => congrArg arrayNorm (funext fun a => twice_d h hr hs hφ a.1.succ p)

theorem twice_transportLength (hφ : SmoothScalar A₄ φ) :
    transportLength h (hr.trans hs) (φ ∘ twice S h hr hs) =
      transportLength h hr φ ∘ twice S h hr hs :=
  funext fun p => congrArg arrayNorm (funext fun a =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => congrArg₂ (· * ·)
      (twice_A h hr hs (j,a.1) p) (twice_d h hr hs hφ j.succ p))

/-- The section gradient of a test is the same on the two prefixes. -/
theorem twice_angular (P : Phases S) (σ : Sign) (θ : Sphere) (hφ : SmoothScalar A₄ φ) :
    ((P.signed σ θ).restrict h (hr.trans hs)).null.angularLength (φ ∘ twice S h hr hs) =
      ((((P.restrict (h.trans_le hr) hs).signed σ θ).restrict h hr).null.angularLength φ) ∘
        twice S h hr hs := by
  funext p
  let n := (((P.restrict (h.trans_le hr) hs).signed σ θ).restrict h hr).null
  have key : ∀ (G : BilinearField A₄ (S.restrict h (hr.trans hs)).M)
      (n' : Coarea.NullSetting (V := X) A₄ G (S.restrict h (hr.trans hs)).J
        (S.restrict h (hr.trans hs)).t (S.restrict h (hr.trans hs)).Leaf
        (S.restrict h (hr.trans hs)).j
        (Coarea.oriented σ ((fun y => P.u σ (y,θ)) ∘ S.inc h (hr.trans hs)))),
      G = inducedField A₄ A₄ (twice S h hr hs)
        ((S.restrict (h.trans_le hr) hs).restrict h hr).g →
        n'.angularLength (φ ∘ twice S h hr hs) p = n.angularLength φ (twice S h hr hs p) := by
    rintro _ n' rfl
    exact (twice_etale S h hr hs).null_angularLength n n' p hφ
  exact key _ ((P.signed σ θ).restrict h (hr.trans hs)).null (twice_metric S h hr hs)

end Maps

section Norms

variable {S : Slab.{u}} {r s : ℝ} (h : 0 < r) (hr : r ≤ s) (hs : s ≤ S.τ)

/-- The norm on a level over the times in I does not change when the slab is restricted. -/
theorem face_times_norm {σ : ℝ} {w : S.M → ℝ} (H : S.Signed σ w) (v : ℝ) (h₀ : 0 < s) {I : Set ℝ}
    (hI : MeasurableSet I) (hi : I ⊆ Icc 0 s) (F : S.M → ℝ) :
    eLpNorm (F ∘ S.inc h₀ hs) 2
        (((H.restrict h₀ hs).face v).restrict {p | (S.restrict h₀ hs).t p ∈ I}) =
      eLpNorm F 2 ((H.face v).restrict {p | S.t p ∈ I}) := by
  have he : MeasurableEmbedding (S.inc h₀ hs) := (S.inc_embedding h₀ hs).measurableEmbedding
  have hm := time_measurable (S := S) hI
  have hj : {p | S.t p ∈ I} ∩ {p | S.t p ∈ Icc 0 s} = {p | S.t p ∈ I} :=
    inter_eq_left.mpr fun p hp => hi hp
  have hs' : {p : (S.restrict h₀ hs).M | (S.restrict h₀ hs).t p ∈ I} =
      S.inc h₀ hs ⁻¹' {p | S.t p ∈ I} := rfl
  rw [← he.eLpNorm_map_measure,hs',← he.restrict_map,H.restrict_face h₀ hs v,
    Measure.restrict_restrict hm,hj]

variable (f : ((S.restrict (h.trans_le hr) hs).restrict h hr).M → ℝ)

/-- The extension by zero to the slab restricts to the given function on both prefixes. -/
theorem extend_twice : (S.extend h (hr.trans hs) (f ∘ twice S h hr hs) ∘
    S.inc (h.trans_le hr) hs) ∘ (S.restrict (h.trans_le hr) hs).inc h hr = f :=
  funext fun q => S.extend_inc h (hr.trans hs) (f ∘ twice S h hr hs) (once S h hr hs q)

theorem twice_total : eLpNorm f 2 ((S.restrict (h.trans_le hr) hs).restrict h hr).dM =
    eLpNorm (f ∘ twice S h hr hs) 2 (S.restrict h (hr.trans hs)).dM := by
  have h₁ := total_prefix (S.restrict (h.trans_le hr) hs) h hr
    (S.extend h (hr.trans hs) (f ∘ twice S h hr hs) ∘ S.inc (h.trans_le hr) hs)
  have h₂ := total_prefix S h (hr.trans hs) (S.extend h (hr.trans hs) (f ∘ twice S h hr hs))
  rw [extend_twice] at h₁
  rw [extend_comp] at h₂
  exact h₁.trans ((S.restrict_total (h.trans_le hr) hs hr _).trans h₂.symm)

theorem twice_slice (q : ℝ≥0∞) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ((S.restrict (h.trans_le hr) hs).restrict h hr).slice q f t =
      (S.restrict h (hr.trans hs)).slice q (f ∘ twice S h hr hs) t := by
  have h₁ := (S.restrict (h.trans_le hr) hs).restrict_slice h hr q
    (S.extend h (hr.trans hs) (f ∘ twice S h hr hs) ∘ S.inc (h.trans_le hr) hs) ht
  have h₂ := S.restrict_slice h (hr.trans hs) q
    (S.extend h (hr.trans hs) (f ∘ twice S h hr hs)) ht
  rw [extend_twice] at h₁
  rw [extend_comp] at h₂
  exact h₁.trans ((S.restrict_slice (h.trans_le hr) hs q _ ⟨ht.1,ht.2.trans hr⟩).trans h₂.symm)

theorem twice_face (P : Phases S) (σ : Sign) (θ : Sphere) (v : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    eLpNorm f 2 (((((P.restrict (h.trans_le hr) hs).signed σ θ).restrict h hr).face v).restrict
        {p | ((S.restrict (h.trans_le hr) hs).restrict h hr).t p ∈ Icc b r}) =
      eLpNorm (f ∘ twice S h hr hs) 2 ((((P.signed σ θ).restrict h (hr.trans hs)).face v).restrict
        {p | (S.restrict h (hr.trans hs)).t p ∈ Icc b r}) := by
  have h₁ := face_norm h hr ((P.restrict (h.trans_le hr) hs).signed σ θ) v hb
    (S.extend h (hr.trans hs) (f ∘ twice S h hr hs) ∘ S.inc (h.trans_le hr) hs)
  have h₂ := face_norm h (hr.trans hs) (P.signed σ θ) v hb
    (S.extend h (hr.trans hs) (f ∘ twice S h hr hs))
  rw [extend_twice] at h₁
  rw [extend_comp] at h₂
  exact h₁.trans ((face_times_norm hs (P.signed σ θ) v (h.trans_le hr) measurableSet_Icc
    (Icc_subset_Icc hb hr) _).trans h₂.symm)

end Norms

section Scalar

variable {S : Slab.{u}} (P : Phases S) {r s : ℝ} (h : 0 < r) (hr : r ≤ s) (hs : s ≤ S.τ)

/-- Corresponding tests have the same size and the same norm of `A∂φ`. -/
theorem twice_test {φ : ((S.restrict (h.trans_le hr) hs).restrict h hr).M → ℝ}
    (hφ : SmoothScalar A₄ φ) :
    size (P.restrict (h.trans_le hr) hs) h hr φ =
      size P h (hr.trans hs) (φ ∘ twice S h hr hs) ∧
    eLpNorm (transportLength h hr φ) 2 ((S.restrict (h.trans_le hr) hs).restrict h hr).dM =
      eLpNorm (transportLength h (hr.trans hs) (φ ∘ twice S h hr hs)) 2
        (S.restrict h (hr.trans hs)).dM := by
  constructor
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun v => biSup_congr fun b hb => ?_
      refine (twice_face h hr hs _ P σ θ v (b := b) hb.1).trans ?_
      exact congrArg (fun F => eLpNorm F 2 _) (twice_angular h hr hs P σ θ hφ).symm
    · refine biSup_congr fun t ht => (twice_slice h hr hs _ 2 ht).trans ?_
      exact congrArg (fun F => Slab.slice _ 2 F t) (twice_gradLength h hr hs hφ).symm
  · rw [twice_transportLength h hr hs hφ]
    exact twice_total h hr hs _

/-- The scalar premise on `[0,r]` has the same constant in the slab and in its restriction. -/
theorem scalar_cut : scalar (P.restrict (h.trans_le hr) hs) r = scalar P r := by
  rw [scalar_eq (P.restrict (h.trans_le hr) hs) h hr,scalar_eq P h (hr.trans hs)]
  refine iInf_congr fun c => iInf_congr_Prop ?_ fun _ => rfl
  constructor
  · intro H φ hφ hN
    have hφ' : SmoothScalar A₄ (φ ∘ once S h hr hs) := hφ.comp (once_extensions S h hr hs)
    obtain ⟨h₁,h₂⟩ := twice_test P h hr hs hφ'
    have h₃ := H (φ ∘ once S h hr hs) hφ' (h₁.trans_lt hN)
    exact h₂.symm.trans_le (h₃.trans_eq (congrArg ((c:ℝ≥0∞) * ·) h₁))
  · intro H φ hφ hN
    obtain ⟨h₁,h₂⟩ := twice_test P h hr hs hφ
    have h₃ := H (φ ∘ twice S h hr hs) ((twice_etale S h hr hs).scalar hφ) (h₁.symm.trans_lt hN)
    exact h₂.trans_le (h₃.trans_eq (congrArg ((c:ℝ≥0∞) * ·) h₁.symm))

end Scalar

end Curvature.LowReference.FramedReference
