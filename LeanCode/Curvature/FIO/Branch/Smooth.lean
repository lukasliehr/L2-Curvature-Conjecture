import Curvature.FIO.Branch.Basic
import Curvature.Initial.Coercivity.Setting.Extension

/-!
# Smoothness away from the zero frequency

Definition 26.2 (`st:fio-b:homogeneous-setting`). Homogeneity only
uses positive dilations. Spatial smoothness for the zero frequency
follows separately from the specified zero value.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch
open Angular (Sphere)
open Initial.Differentiate (unit unit_apply)
open Initial.Coercivity (radial radial_smooth)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def Ω : Set (X × X) := univ ×ˢ ({0}ᶜ : Set X)

theorem open_Ω : IsOpen Ω :=
  isOpen_univ.prod isClosed_singleton.isOpen_compl

theorem unit_scale {s : ℝ} (hs : 0 < s) (ξ : X) : unit (s • ξ) = unit ξ := by
  by_cases h : ξ = 0
  · rw [h,smul_zero]
  apply Subtype.ext
  rw [unit_apply (smul_ne_zero hs.ne' h),unit_apply h,norm_smul,Real.norm_of_nonneg hs.le,
    mul_inv_rev,mul_smul,inv_smul_smul₀ hs.ne']

theorem smooth_unit {ξ : X} (hξ : ξ ≠ 0) : ContMDiffAt 𝓘(ℝ,X) (𝓡 2) ∞ unit ξ := by
  let c := ‖ξ‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hξ)
  have he : (unit ξ).val = c • ξ := unit_apply hξ
  have hu := radial_smooth (unit ξ)
  rw [he] at hu
  have hf : ContDiff ℝ ∞ (fun z : X => c • z) := contDiff_id.const_smul _
  refine (hu.comp ξ (hf.contMDiff ξ)).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show ξ ∈ ({0}ᶜ : Set X) from hξ)] with ζ hz
  have hn := smul_ne_zero hc.ne' (show ζ ≠ 0 from hz)
  rw [Function.comp_apply,← unit_scale hc ζ]
  apply Subtype.ext
  rw [unit_apply hn,radial,dif_neg hn]

theorem frequency_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X → E} (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω) :
    ContDiffOn ℝ ∞ (fun z : X × X => fderiv ℝ (f z.1) z.2) Ω := by
  refine ((hf.fderiv_of_isOpen open_Ω (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ X X))).congr ?_
  rintro ⟨x,ξ⟩ hz
  have hd := ((hf.contDiffAt (open_Ω.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp ξ (hasFDerivAt_prodMk_right x ξ)).fderiv

theorem spatial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X → E} (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω) :
    ContDiffOn ℝ ∞ (fun z : X × X => fderiv ℝ (fun y => f y z.2) z.1) Ω := by
  refine ((hf.fderiv_of_isOpen open_Ω (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inl ℝ X X))).congr ?_
  rintro ⟨x,ξ⟩ hz
  have hd := ((hf.contDiffAt (open_Ω.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he := hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ξ)
  exact he.fderiv

namespace Data
variable (d : Data) (σ : Sign) (N : Scale)

theorem smooth_φ : ContDiffOn ℝ ∞ (fun z : X × X => d.φ σ z.1 z.2) Ω := by
  intro z hz
  have hh : ContMDiffAt 𝓘(ℝ,X × X) (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)) ∞
      (fun p : X × X => (p.1,unit p.2)) z :=
    contDiffAt_fst.contMDiffAt.prodMk ((smooth_unit hz.2).comp z contDiffAt_snd.contMDiffAt)
  exact ((contDiffAt_snd.norm ℝ (show z.2 ≠ 0 from hz.2)).mul
    (((d.smooth σ) _).comp z hh).contDiffAt).contDiffWithinAt

theorem smooth_W : ContDiffOn ℝ ∞ (fun z : X × X => d.W σ z.1 z.2) Ω :=
  (d.smooth_φ σ).sub (contDiffOn_fst.inner ℝ contDiffOn_snd)

theorem smooth_V : ContDiffOn ℝ ∞ (fun z : X × X => d.V σ N z.1 z.2) Ω :=
  ((d.smooth_τ N).comp contDiff_snd).contDiffOn.mul (d.smooth_W σ)

theorem smooth_Φ : ContDiffOn ℝ ∞ (fun z : X × X => d.Φ σ N z.1 z.2) Ω :=
  (contDiffOn_fst.inner ℝ contDiffOn_snd).add (d.smooth_V σ N)

theorem smooth_ξ (x : X) : ContDiffOn ℝ ∞ (d.Φ σ N x) ({0}ᶜ : Set X) :=
  (d.smooth_Φ σ N).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨trivial,hz⟩

theorem smooth_W_x (ξ : X) : ContDiff ℝ ∞ (fun y => d.W σ y ξ) := by
  have hh : ContMDiff 𝓘(ℝ,X) (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)) ∞
      (fun z : X => (z,unit ξ)) := by
    exact contMDiff_id.prodMk contMDiff_const
  have hp : ContDiff ℝ ∞ (fun y => d.p σ (y,unit ξ)) :=
    contMDiff_iff_contDiff.mp ((d.smooth σ).comp hh)
  exact (contDiff_const.mul hp).sub (contDiff_id.inner ℝ contDiff_const)

theorem smooth_V_x (ξ : X) : ContDiff ℝ ∞ (fun y => d.V σ N y ξ) :=
  contDiff_const.mul (d.smooth_W_x σ ξ)

theorem smooth_x (ξ : X) : ContDiff ℝ ∞ (fun y => d.Φ σ N y ξ) :=
  (contDiff_id.inner ℝ contDiff_const).add (d.smooth_V_x σ N ξ)

theorem smooth_Y {ξ : X} (hξ : ξ ≠ 0) : ContDiff ℝ ∞ (d.Y σ N ξ) :=
  (InnerProductSpace.toDual ℝ X).symm.contDiff.comp
    ((frequency_smooth (f := d.Φ σ N) (d.smooth_Φ σ N)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial,hξ⟩)

theorem Y_pair (ξ x v : X) :
    ⟪d.Y σ N ξ x,v⟫ = fderiv ℝ (d.Φ σ N x) ξ v :=
  DFunLike.congr_fun ((InnerProductSpace.toDual ℝ X).apply_symm_apply _) v

theorem Y_exterior {ξ x : X} (_hξ : ξ ≠ 0) (hx : x ∉ d.K) : d.Y σ N ξ x = x := by
  have he : d.Φ σ N x = (InnerProductSpace.toDual ℝ X) x := funext (d.Φ_exterior σ N hx)
  rw [Y,he,ContinuousLinearMap.fderiv,LinearIsometryEquiv.symm_apply_apply]

theorem W_scale {s : ℝ} (hs : 0 < s) (x ξ : X) : d.W σ x (s • ξ) = s • d.W σ x ξ := by
  unfold W deviation homogeneous
  rw [norm_smul,Real.norm_of_nonneg hs.le,unit_scale hs,
    real_inner_smul_right,smul_eq_mul]
  ring

end Data
end Curvature.FIO.Branch
