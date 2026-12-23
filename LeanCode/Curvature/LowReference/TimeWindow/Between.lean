import Curvature.Atoms.Setting.Tests
import Curvature.ProductSlab.PullbackFrame
import Curvature.ProductSlab.PullbackPhase
import Curvature.Strategy.SignedFamily.Fixed

/-!
# The inclusion of a prefix in a longer prefix

For `st:a33-reference-window:fixed-caps`. For `0 < q ≤ r ≤ S` a smooth test on `t⁻¹([0,r])`
restricts to a smooth test on `t⁻¹([0,q])`. The inclusion is a local isometry which preserves the
clock, the frame, the connection array and the section gradient of the signed phases, up to both
caps. No function on a shorter prefix is extended. The inclusion of a prefix in the slab also
preserves the wave operator on scalars.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Angular (Sphere)
open Harmonic (X)
open Strategy (Slab Phases Sign)
open TimeCut (Cut)

universe u

local notation "A₄" => 𝓡∂ 4

/-- A map into a time cut with smooth chart extensions in the full slab has them in the cut. -/
theorem corestrict_extensions {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace N]
    [ChartedSpace H' N] {B : ModelWithCorners ℝ E' H'} {t : M → ℝ} {K : Time.Domain}
    (C : TimeCut.Structure I t K) {j : N → Cut t K}
    (he : HasChartExtensions B I ((Subtype.val : Cut t K → M) ∘ j)) :
    letI := C.charts
    HasChartExtensions B A₄ j := by
  letI := C.charts
  intro p q r hp hr
  have hm := mem_extChartAt_source (I := I) (j p).val
  obtain ⟨f,U,D⟩ := he p q _ hp hm
  obtain ⟨w,V,ho,hv,hw,hh⟩ := C.forward _ _ _ hr hm
  have hmap (z) (hz : z ∈ (extChartAt B q).source)
      (hx : extChartAt B q z ∈ U ∩ f ⁻¹' V) :=
    hh (j z) (D.mapsTo z hz hx.1) (by erw [← D.agrees z hz hx.1]; exact hx.2)
  refine ⟨w ∘ f,U ∩ f ⁻¹' V,D.smooth.continuousOn.isOpen_inter_preimage D.isOpen ho,
    ⟨D.mem,?_⟩, hw.comp (D.smooth.mono inter_subset_left) inter_subset_right,
    fun z hz hx => (hmap z hz hx).1,fun z hz hx => ?_⟩
  · rw [mem_preimage, D.agrees _ hp D.mem]
    exact hv
  · rw [Function.comp_apply,D.agrees _ hz hx.1]
    exact (hmap z hz hx).2

variable (S : Slab.{u}) {q r : ℝ} (h₀ : 0 < q) (hqr : q ≤ r) (hr : r ≤ S.τ)

/-- The inclusion of `t⁻¹([0,q])` in `t⁻¹([0,r])`. -/
def between : (S.restrict h₀ (hqr.trans hr)).M → (S.restrict (h₀.trans_le hqr) hr).M :=
  fun p => ⟨S.inc h₀ (hqr.trans hr) p,p.property.1,p.property.2.trans hqr⟩

theorem inc_between : S.inc (h₀.trans_le hqr) hr ∘ between S h₀ hqr hr =
    S.inc h₀ (hqr.trans hr) := rfl

theorem between_smooth : ContMDiff A₄ A₄ ∞ (between S h₀ hqr hr) :=
  (S.cutting (h₀.trans_le hqr) hr).corestrict (f := between S h₀ hqr hr) le_rfl
    (S.inc_smooth h₀ (hqr.trans hr))

theorem between_chain (p : (S.restrict h₀ (hqr.trans hr)).M) :
    mfderiv A₄ A₄ (S.inc h₀ (hqr.trans hr)) p =
      (mfderiv A₄ A₄ (S.inc (h₀.trans_le hqr) hr) (between S h₀ hqr hr p)).comp
        (mfderiv A₄ A₄ (between S h₀ hqr hr) p) :=
  mfderiv_comp p ((S.inc_smooth (h₀.trans_le hqr) hr).mdifferentiable (by simp) _)
    ((between_smooth S h₀ hqr hr).mdifferentiable (by simp) p)

/-- The inclusion is a local diffeomorphism with smooth extensions at the caps. -/
theorem between_etale : ProductSlab.Etale A₄ A₄ (between S h₀ hqr hr) where
  dim := rfl
  smooth := between_smooth S h₀ hqr hr
  extensions := corestrict_extensions (S.cutting (h₀.trans_le hqr) hr)
    (S.inc_extensions h₀ (hqr.trans hr))
  invertible p := by
    obtain ⟨e,he⟩ := (S.cutting (h₀.trans_le hqr) hr).invertible (between S h₀ hqr hr p)
    obtain ⟨f,hf⟩ := (S.cutting h₀ (hqr.trans hr)).invertible p
    refine ⟨f.trans e.symm,ContinuousLinearMap.ext fun v => ?_⟩
    have h := DFunLike.congr_fun (between_chain S h₀ hqr hr p) v
    have h₁ : f v = e (mfderiv A₄ A₄ (between S h₀ hqr hr) p v) :=
      (DFunLike.congr_fun hf v).trans (h.trans (DFunLike.congr_fun he _).symm)
    exact (congrArg e.symm h₁).trans (e.symm_apply_apply _)

/-- The inclusion is isometric. -/
theorem between_metric : (S.restrict h₀ (hqr.trans hr)).g =
    inducedField A₄ A₄ (between S h₀ hqr hr) (S.restrict (h₀.trans_le hqr) hr).g := by
  funext p
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inducedField_apply,S.inc_metric h₀ (hqr.trans hr),S.inc_metric (h₀.trans_le hqr) hr,
    between_chain S h₀ hqr hr p]
  rfl

theorem between_frame (μ : Fin 4) (p : (S.restrict h₀ (hqr.trans hr)).M) :
    mfderiv A₄ A₄ (between S h₀ hqr hr) p ((S.restrict h₀ (hqr.trans hr)).e μ p) =
      (S.restrict (h₀.trans_le hqr) hr).e μ (between S h₀ hqr hr p) := by
  refine ((S.cutting (h₀.trans_le hqr) hr).invertible (between S h₀ hqr hr p)).injective ?_
  refine Eq.trans ?_ (S.inc_frame (h₀.trans_le hqr) hr μ (between S h₀ hqr hr p)).symm
  refine Eq.trans ?_ (S.inc_frame h₀ (hqr.trans hr) μ p)
  exact (DFunLike.congr_fun (between_chain S h₀ hqr hr p) _).symm

variable {S} {φ : (S.restrict (h₀.trans_le hqr) hr).M → ℝ}

theorem between_scalar (hφ : SmoothScalar A₄ φ) : SmoothScalar A₄ (φ ∘ between S h₀ hqr hr) :=
  (between_etale S h₀ hqr hr).scalar hφ

theorem between_d (hφ : SmoothScalar A₄ φ) (μ : Fin 4) (p : (S.restrict h₀ (hqr.trans hr)).M) :
    (S.restrict h₀ (hqr.trans hr)).d μ (φ ∘ between S h₀ hqr hr) p =
      (S.restrict (h₀.trans_le hqr) hr).d μ φ (between S h₀ hqr hr p) := by
  refine ((between_etale S h₀ hqr hr).deriv hφ.mdifferentiable p _).trans ?_
  rw [between_frame S h₀ hqr hr]
  rfl

theorem between_A (a : Fin 3 × Strategy.Pair) (p : (S.restrict h₀ (hqr.trans hr)).M) :
    (S.restrict h₀ (hqr.trans hr)).A a p =
      (S.restrict (h₀.trans_le hqr) hr).A a (between S h₀ hqr hr p) :=
  (congrFun (S.restrict_A h₀ (hqr.trans hr) a) p).trans
    (congrFun (S.restrict_A (h₀.trans_le hqr) hr a) (between S h₀ hqr hr p)).symm

/-- The array `A_j ∂^j φ` restricts. -/
theorem between_transport (hφ : SmoothScalar A₄ φ) (a : Strategy.Pair × Unit)
    (p : (S.restrict h₀ (hqr.trans hr)).M) :
    (S.restrict h₀ (hqr.trans hr)).transportScalar (φ ∘ between S h₀ hqr hr) a p =
      (S.restrict (h₀.trans_le hqr) hr).transportScalar φ a (between S h₀ hqr hr p) := by
  have h (j : Fin 3) := congrArg₂ (· * ·) (between_A h₀ hqr hr (j,a.1) p)
    (between_d h₀ hqr hr hφ j.succ p)
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h j

/-- The section gradient of a test restricts. -/
theorem between_angular (P : Phases S) (σ : Sign) (θ : Sphere) (hφ : SmoothScalar A₄ φ)
    (p : (S.restrict h₀ (hqr.trans hr)).M) :
    ((P.signed σ θ).restrict h₀ (hqr.trans hr)).null.angularLength (φ ∘ between S h₀ hqr hr) p =
      ((P.signed σ θ).restrict (h₀.trans_le hqr) hr).null.angularLength φ
        (between S h₀ hqr hr p) := by
  let n := ((P.signed σ θ).restrict (h₀.trans_le hqr) hr).null
  have key : ∀ (G : BilinearField A₄ (S.restrict h₀ (hqr.trans hr)).M)
      (n' : Coarea.NullSetting (V := X) A₄ G (S.restrict h₀ (hqr.trans hr)).J
        (S.restrict h₀ (hqr.trans hr)).t (S.restrict h₀ (hqr.trans hr)).Leaf
        (S.restrict h₀ (hqr.trans hr)).j
        (Coarea.oriented σ ((fun y => P.u σ (y,θ)) ∘ S.inc h₀ (hqr.trans hr)))),
      G = inducedField A₄ A₄ (between S h₀ hqr hr) (S.restrict (h₀.trans_le hqr) hr).g →
        n'.angularLength (φ ∘ between S h₀ hqr hr) p = n.angularLength φ
          (between S h₀ hqr hr p) := by
    rintro _ n' rfl
    exact (between_etale S h₀ hqr hr).null_angularLength n n' p hφ
  exact key _ ((P.signed σ θ).restrict h₀ (hqr.trans hr)).null (between_metric S h₀ hqr hr)

/-! ### The inclusion of a prefix in the slab -/

section Slab

variable (S) {s : ℝ} (h₁ : 0 < s) (hs : s ≤ S.τ)

theorem total_prefix (f : S.M → ℝ) :
    eLpNorm (f ∘ S.inc h₁ hs) 2 (S.restrict h₁ hs).dM = S.total s f :=
  ((S.restrict h₁ hs).total_last _).symm.trans (S.restrict_total h₁ hs le_rfl f)

theorem inc_etale : ProductSlab.Etale A₄ A₄ (S.inc h₁ hs) where
  dim := rfl
  smooth := S.inc_smooth h₁ hs
  extensions := S.inc_extensions h₁ hs
  invertible := (S.cutting h₁ hs).invertible

/-- The wave operator on scalars restricts to a prefix. -/
theorem restrict_box {f : S.M → ℝ} (hf : SmoothScalar A₄ f) :
    (S.restrict h₁ hs).setting.box (f ∘ S.inc h₁ hs) = S.setting.box f ∘ S.inc h₁ hs := by
  have key : ∀ (G : BilinearField A₄ (S.restrict h₁ hs).M)
      (C : Connection.Setting A₄ G (S.restrict h₁ hs).t),
      G = inducedField A₄ A₄ (S.inc h₁ hs) S.g →
        (∀ p μ, mfderiv A₄ A₄ (S.inc h₁ hs) p (C.e μ p) = S.setting.e μ (S.inc h₁ hs p)) →
          C.box (f ∘ S.inc h₁ hs) = S.setting.box f ∘ S.inc h₁ hs := by
    rintro _ C rfl hC
    exact funext fun p => (inc_etale S h₁ hs).box_map S.setting C hC p hf
  exact key _ (S.restrict h₁ hs).setting (funext fun p => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => S.inc_metric h₁ hs p u v) fun p μ => S.inc_frame h₁ hs μ p

end Slab

end Curvature.LowReference.TimeWindow
