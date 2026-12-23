import Curvature.Optical.FixedFace.Traces.Face
import Curvature.Optical.FixedFace.Traces.Local
import Curvature.Optical.SignedFaces.Chart
import Curvature.Optical.SignedFaces.Extensions

/-!
# Signed optical faces as normalized incoming faces

Every transported chart of a face of `st:fd149-2:faces` with the constant K gives a normalized
face of `st:fd109-3:face` for each constant `K' ≥ max(K,2)`. The optical data on the open slab are
those of `U = σu_σ`. All coefficients and the phase extend smoothly across both caps.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere)
open ClosedData (times includeInterior cylinder)
open Coarea (ExtendsAt)
open Connection.Temporal (slab_chart)
open FixedFace.Traces (openStrip openStrip_open openStrip_sub strip_unique inside inside_val
  sectionMetric spaceZ)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalFoliation (box box_atlas)
open BoundaryOptics (identity_atlas in_box)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open RaySup (strip)
open ShortNull (Strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)
local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "ι" => ClosedData.includeInterior

variable {S Λ : ℝ} {D : UniformProduct S Λ}

namespace FaceChart

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K : ℝ} (C : FaceChart W σ θ v K)
    {z : ℝ × X}

/-- The spatial component of the chart. -/
def x (z : ℝ × X) : Space := (C.Φ z).2

theorem coords_eq (hz : z ∈ strip S) : incl (C.Φ z) = (z.1,C.x z) :=
  Prod.ext (C.over_time z hz) rfl

/-- The chart in the coordinates of `ℝ × ℝ³` extends smoothly across the caps. -/
theorem coords_ext (hz : z ∈ strip S) : ExtendsAt ∞ (strip S) z fun w => incl (C.Φ w) := by
  have h := (C.extension z hz (C.Φ z) (mem_extChartAt_source _)).smooth_comp hz
    (bwd_smooth (C.Φ z))
  refine h.congr_germ ?_
  have hc : ContinuousWithinAt C.Φ (strip S) z := (C.smooth z hz).continuousWithinAt
  filter_upwards [hc.eventually_mem ((isOpen_extChartAt_source (I := A) (C.Φ z)).mem_nhds
    (mem_extChartAt_source _))] with w hw
  exact (bwd_chart hw).symm

theorem x_ext (hz : z ∈ strip S) : ExtendsAt ∞ (strip S) z C.x :=
  (C.coords_ext hz).smooth_comp hz contDiff_snd

theorem x_smooth : ContDiffOn ℝ ∞ C.x (strip S) := fun _ hz => (C.x_ext hz).regular hz

/-- The derivative of the chart in the coordinates of `ℝ × ℝ³`, taken within the strip. -/
def dΦ (z : ℝ × X) : ℝ × X →L[ℝ] Event :=
  (dι (C.Φ z)).comp (mfderivWithin 𝓒 A C.Φ (strip S) z)

theorem coords_deriv (hz : z ∈ strip S) :
    HasFDerivWithinAt (fun w => incl (C.Φ w)) (C.dΦ z) (strip S) z := by
  have h := (incl_mdifferentiable (C.Φ z)).comp_hasMFDerivWithinAt z
    ((C.smooth z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  exact h.hasFDerivWithinAt

theorem push_time (hz : z ∈ strip S) (w : ℝ × X) : (C.dΦ z w).1 = w.1 := by
  have h₁ := (C.coords_deriv hz).fst
  have h₂ : HasFDerivWithinAt (fun w => (incl (C.Φ w)).1) (ContinuousLinearMap.fst ℝ ℝ X)
      (strip S) z := hasFDerivWithinAt_fst.congr (fun y hy => C.over_time y hy) (C.over_time z hz)
  exact DFunLike.congr_fun ((strip_unique D.length z hz).eq h₁ h₂) w

/-- The derivative of the spatial component along a section. -/
theorem x_section (hz : z ∈ strip S) : HasFDerivAt (fun y => C.x (z.1,y))
    ((ContinuousLinearMap.snd ℝ ℝ Space).comp ((C.dΦ z).comp
      (ContinuousLinearMap.inr ℝ ℝ X))) z.2 := by
  have hi : HasFDerivWithinAt (fun y : X => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ X) univ z.2 :=
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
  have h := HasFDerivWithinAt.comp z.2 (C.coords_deriv hz).snd hi
    (fun y _ => (⟨hz.1,mem_univ y⟩ : (z.1,y) ∈ strip S))
  exact hasFDerivWithinAt_univ.mp h

/-- The chart as a map into the open product. -/
def open_ (hS : 0 < S) (z : ℝ × X) : times 0 S × Space := (inside hS z.1,C.x z)

variable (hS : 0 < S)

theorem open_include (hz : z ∈ openStrip S) : ι (C.open_ hS z) = incl (C.Φ z) := by
  rw [C.coords_eq (openStrip_sub hz)]
  exact Prod.ext (inside_val hS hz.1) rfl

theorem open_inner (hz : z ∈ openStrip S) : D.inner (C.open_ hS z) = C.Φ z :=
  incl_injective (C.open_include hS hz)

theorem open_smooth : ContMDiffOn 𝓒 A₀ ∞ (C.open_ hS) (openStrip S) := by
  let t : times 0 S := inside hS (S/2)
  let β := box t (OpenPartialHomeomorph.refl Space)
  have hb := contMDiffOn_symm_of_mem_maximalAtlas (box_atlas t identity_atlas)
  have hF : ContMDiffOn 𝓒 A₀ ∞ (fun w => incl (C.Φ w)) (openStrip S) :=
    contMDiffOn_iff_contDiffOn.mpr
      (fun z hz => ((C.coords_ext (openStrip_sub hz)).regular (openStrip_sub hz)).mono
        openStrip_sub)
  have hm : MapsTo (fun w => incl (C.Φ w)) (openStrip S) β.target := fun z hz => by
    rw [NormalFoliation.box_target]
    refine ⟨?_,mem_univ _⟩
    change (incl (C.Φ z)).1 ∈ Ioo 0 S
    rw [C.coords_eq (openStrip_sub hz)]
    exact hz.1
  refine (hb.comp hF hm).congr fun z hz => ?_
  have h : β (C.open_ hS z) = incl (C.Φ z) := C.open_include hS hz
  change C.open_ hS z = β.symm (incl (C.Φ z))
  rw [← h]
  refine (β.left_inv ?_).symm
  rw [NormalFoliation.box_source]
  exact ⟨mem_univ _,mem_univ _⟩

/-- The differential of the chart into the open product. -/
theorem open_deriv (hz : z ∈ openStrip S) (w : ℝ × X) :
    (mfderiv 𝓒 A₀ (C.open_ hS) z w : Event) = C.dΦ z w := by
  have hm : MDifferentiableAt 𝓒 A₀ (C.open_ hS) z :=
    ((C.open_smooth hS).contMDiffAt (openStrip_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply z (SlabMetric.include_smooth.mdifferentiable (by simp)
    (C.open_ hS z)) hm w
  rw [SlabMetric.include_deriv] at h
  refine h.symm.trans ?_
  have he : ι ∘ C.open_ hS =ᶠ[𝓝 z] fun w => incl (C.Φ w) :=
    (openStrip_open.eventually_mem hz).mono fun y hy => C.open_include hS hy
  have hd := (C.coords_deriv (openStrip_sub hz)).hasFDerivAt (FixedFace.Traces.strip_nhds hz)
  rw [mfderiv_eq_fderiv,he.fderiv_eq (𝕜 := ℝ),hd.fderiv]
  rfl

/-- The open face carried by the interior of a chart. -/
theorem open_face : Transported.OpenFace (W.optical σ θ) (openStrip S) (C.open_ hS) v where
  isOpen := openStrip_open
  maps _ _ := mem_univ _
  smooth := C.open_smooth hS
  immersion z hz u w h := by
    have hh : (mfderiv 𝓒 A₀ (C.open_ hS) z u : Event) = mfderiv 𝓒 A₀ (C.open_ hS) z w := h
    rw [C.open_deriv hS hz,C.open_deriv hS hz] at hh
    exact C.slab.immersion (openStrip_sub hz) ((incl_invertible (C.Φ z)).injective hh)
  time z hz := inside_val hS hz.1
  level z hz := by
    rw [W.optical_U,C.open_inner hS hz]
    exact C.level (openStrip_sub hz)
  transported z hz := by
    have h₀ : C.dΦ z (1,0) = D.n (incl (C.Φ z)) • dι (C.Φ z) ((W.phase σ).ell (C.Φ z) θ) := by
      refine (congrArg (dι (C.Φ z)) (C.velocity z (openStrip_sub hz))).trans ?_
      rw [map_smul,D.lapse_eq]
    have h₁ := (C.open_deriv hS hz (1,0)).trans h₀
    have h₂ : ((W.optical σ θ).L (C.open_ hS z) : Event) =
        dι (C.Φ z) ((W.phase σ).ell (C.Φ z) θ) := by
      have h := D.push_deriv (C.open_ hS z) ((W.optical σ θ).L (C.open_ hS z))
      rw [W.optical_L] at h
      rw [← h,C.open_inner hS hz]
    have h₃ : D.base.lapseValue (C.open_ hS z) = D.n (incl (C.Φ z)) := by
      rw [← C.open_include hS hz]
      rfl
    refine h₁.trans ?_
    rw [← h₂,← h₃]
    rfl

/-- The section metric of the chart in the coordinates of the slices. -/
theorem section_metric (hz : z ∈ strip S) (w w' : X) : sectionMetric D.base C.x z w w' =
    D.field (C.Φ z) (mfderivWithin 𝓒 A C.Φ (strip S) z ((0,w) : ℝ × X))
      (mfderivWithin 𝓒 A C.Φ (strip S) z ((0,w') : ℝ × X)) := by
  have hx (w : X) : spaceZ C.x z w = (C.dΦ z (0,w)).2 := by
    rw [spaceZ,mfderiv_eq_fderiv,(C.x_section hz).fderiv]
    rfl
  change _ = D.slabMetric.metric (incl (C.Φ z)) (C.dΦ z (0,w)) (C.dΦ z (0,w'))
  rw [SlabMetric.metric_apply,C.push_time hz,C.push_time hz,mul_zero,zero_add,C.coords_eq hz,
    ← hx,← hx]
  rfl

/-- **The normalized face of a transported chart.** -/
def traces {K' : ℝ} (hK : K ≤ K') (h₂ : 2 ≤ K') : FixedFace.Traces.Face K' S D.base where
  bound := C.one_le.trans hK
  time := ⟨D.length,D.time⟩
  Ω := univ
  isOpen := isOpen_univ
  U := (fun q => W.U σ (q,θ)) ∘ SlabMetric.points (start D)
  optical := W.optical σ θ
  agrees p _ := congrArg (fun q => W.U σ (q,θ))
    (SlabMetric.points_incl (start D) (D.inner p)).symm
  lapse_ext χ hχ p _ hp hx := SlabMetric.extends_chart hχ (by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le]) hx
    (slab_chart.mp D.slabMetric.smooth_n p ⟨by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le],mem_univ _⟩)
  spatial_ext χ hχ p _ hp hx := SlabMetric.extends_coefficients hχ (by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le]) hx
    (slab_chart.mp D.slabMetric.smooth_h p ⟨by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le],mem_univ _⟩)
  phase_ext χ hχ p _ hp hx := SlabMetric.extends_chart hχ (by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le]) hx
    (SlabMetric.scalar_extends (W.U_smooth σ θ) (start D) (by
      rcases hp with hp | hp <;> rw [hp]
      exacts [left_mem_Icc.mpr D.length.le,right_mem_Icc.mpr D.length.le]))
  v₀ := v
  x := C.x
  continuous := C.x_smooth.continuousOn
  chart χ hχ z hz hx := (C.x_ext hz).postcomp hz χ.open_source hx
    (contMDiffOn_of_mem_maximalAtlas hχ).contDiffOn
  bijective := by
    refine ⟨fun z hz => ⟨⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩,?_⟩,fun z hz w hw h => ?_,
      fun p hp => ?_⟩
    · change W.U σ (SlabMetric.points (start D) (z.1,C.x z),θ) = v
      rw [← C.coords_eq hz,SlabMetric.points_incl]
      exact C.level hz
    · have h' : (z.1,C.x z) = (w.1,C.x w) := h
      rw [← C.coords_eq hz,← C.coords_eq hw] at h'
      exact congrArg Subtype.val
        (C.embedding.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) (incl_injective h'))
    · have hq : ((⟨p.1,hp.1.1.1⟩,p.2) : D.times × Space) ∈ W.face σ θ v := by
        have h := hp.2
        change W.U σ (SlabMetric.points (start D) (p.1,p.2),θ) = v at h
        rwa [SlabMetric.points_mem (start D) hp.1.1.1] at h
      rw [← C.image] at hq
      obtain ⟨z,hz,he⟩ := hq
      refine ⟨z,hz,?_⟩
      change (z.1,C.x z) = p
      rw [← C.coords_eq hz,he]
      rfl
  interior := C.open_face D.length
  metric z hz w := by
    have h := C.bounds z hz w
    have hK₀ : 0 < K := zero_lt_one.trans_le C.one_le
    rw [C.section_metric hz]
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hK₀ hK) (sq_nonneg _)).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩
  lapse z hz := D.lapse (z.1,C.x z) ⟨hz.1,mem_univ _⟩
  nullLapse z hz := by
    refine le_trans ?_ h₂
    change (W.optical σ θ).b (C.open_ D.length z) ≤ 2
    rw [W.optical_b]
    exact (W.null_lapse σ _ θ).2

end FaceChart

end Curvature.Optical.SignedFaces
