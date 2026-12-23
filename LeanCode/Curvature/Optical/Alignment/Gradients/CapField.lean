import Curvature.Optical.Alignment.Gradients.Algebra
import Curvature.Optical.Alignment.SectionField

/-!
# The coefficients of the component gradients on a single slice

The pointwise part of Lemma `st:fd115-3:gradients` at `S = 0`. On the screen of a section the
derivative of `ΠE_i` is `g(∇_XE_i,Y) - N^iθ(X,Y)`, and the derivative of `N^i` is
`θ(X,ΠE_i) + g(∇_XE_i,N)`. The identity of Lemma `st:fd115-3:component-identity` is written in the
orthonormal frame of the leaf.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open ScreenRules (chartNabla frameArray_chart chartNabla_sum)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

namespace CapBackground
variable (B : CapBackground Λ) (σ : Sign) (θ : Sphere) (x : Space)

theorem V_smooth : ContDiff ℝ ∞ (B.V σ θ) :=
  contMDiff_vectorSpace_iff_contDiff.mp fun y => (B.phase σ).N_section y θ

theorem normalComp_smooth (i : Fin 3) : ContDiff ℝ ∞ (B.normalComp σ θ i) :=
  ((contDiffOn_univ.mp B.metric_on.smooth).clm_apply (B.V_smooth σ θ)).clm_apply (B.smooth_E i)

/-- The projection `ΠE_i = E_i - N^iN` of the common frame. -/
def screenLeg (i : Fin 3) (x : Space) : Space := B.E i x - B.normalComp σ θ i x • B.V σ θ x

theorem screenLeg_smooth (i : Fin 3) : ContDiff ℝ ∞ (B.screenLeg σ θ i) :=
  (B.smooth_E i).sub ((B.normalComp_smooth σ θ i).smul (B.V_smooth σ θ))

theorem proj_leg (i : Fin 3) : (B.phase σ).proj x θ (B.E i x) = B.screenLeg σ θ i x := rfl

theorem screenLeg_normal (i : Fin 3) : form B.g x (B.screenLeg σ θ i x) (B.V σ θ x) = 0 :=
  ((B.phase σ).form_symm x _ _).trans ((B.phase σ).proj_normal x θ _)

/-- The components of `ΠE_i` on the screen are those of `E_i`. -/
theorem screenLeg_pair (i : Fin 3) {w : Space} (hw : form B.g x w (B.V σ θ x) = 0) :
    form B.g x (B.screenLeg σ θ i x) w = form B.g x (B.E i x) w := by
  rw [screenLeg,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,
    ((B.phase σ).form_symm x _ _).trans hw,smul_zero,sub_zero]

/-- The bilinear form `χ + k_P`, which is the derivative of the unit normal on the screen. -/
def bend (x u w : Space) : ℝ := B.chi σ θ x ![u,w] + B.second σ θ x ![u,w]

theorem normal_derivative {u w : Space} (hu : form B.g x u (B.V σ θ x) = 0)
    (hw : form B.g x w (B.V σ θ x) = 0) :
    form B.g x (chartNabla (form B.g) (B.V σ θ) x u) w = B.bend σ θ x u w := by
  let H := B.phase σ
  rw [← B.nabla_flat σ x (B.V_smooth σ θ) u]
  change H.theta x θ u w = (H.theta x θ (H.proj x θ u) (H.proj x θ w) -
    form B.k x (H.proj x θ u) (H.proj x θ w)) + form B.k x (H.proj x θ u) (H.proj x θ w)
  rw [H.proj_eq x θ hu,H.proj_eq x θ hw,sub_add_cancel]

theorem normal_derivative_unit (u : Space) :
    form B.g x (chartNabla (form B.g) (B.V σ θ) x u) (B.V σ θ x) = 0 := by
  rw [← B.nabla_flat σ x (B.V_smooth σ θ) u]
  exact (B.phase σ).nabla_unit x θ u

/-- The derivative of the common frame in terms of the connection array. -/
theorem spin_slice (i : Fin 3) (u w : Space) :
    form B.g x (chartNabla (form B.g) (B.E i) x u) w =
      spin (form B.g x) (fun j => B.E j x) (fun I => B.spatialArray I x) i u w := by
  have hc (j l : Fin 3) : form B.g x (chartNabla (form B.g) (B.E i) x (B.E j x)) (B.E l x) =
      B.spatialArray (j,l,i) x :=
    (congrFun (congrFun (frameArray_chart B.riemannian B.smooth_E j x) l) i).symm
  conv_lhs => rw [← B.frame_expand_slice x u,chartNabla_sum,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul]
  conv_lhs => rw [← B.frame_expand_slice x w,map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,smul_eq_mul,hc j l]
  ring

theorem screenLeg_derivative (i : Fin 3) (u : Space) :
    chartNabla (form B.g) (B.screenLeg σ θ i) x u = chartNabla (form B.g) (B.E i) x u -
      (B.normalComp σ θ i x • chartNabla (form B.g) (B.V σ θ) x u +
        fderiv ℝ (B.normalComp σ θ i) x u • B.V σ θ x) := by
  have h₁ := ((B.smooth_E i).differentiable (by simp) x).hasFDerivAt
  have h₂ := ((B.normalComp_smooth σ θ i).differentiable (by simp) x).hasFDerivAt
  have h₃ := ((B.V_smooth σ θ).differentiable (by simp) x).hasFDerivAt
  have h : fderiv ℝ (B.screenLeg σ θ i) x u = fderiv ℝ (B.E i) x u -
      (B.normalComp σ θ i x • fderiv ℝ (B.V σ θ) x u +
        fderiv ℝ (B.normalComp σ θ i) x u • B.V σ θ x) :=
    DFunLike.congr_fun (h₁.sub (h₂.smul h₃)).fderiv u
  simp only [chartNabla,h,screenLeg,map_sub,map_smul,smul_add]
  abel

/-- The derivative of `ΠE_i` on the screen. -/
theorem screenLeg_bend (i : Fin 3) {u w : Space} (hu : form B.g x u (B.V σ θ x) = 0)
    (hw : form B.g x w (B.V σ θ x) = 0) :
    form B.g x (chartNabla (form B.g) (B.screenLeg σ θ i) x u) w =
      spin (form B.g x) (fun j => B.E j x) (fun I => B.spatialArray I x) i u w -
        B.normalComp σ θ i x * B.bend σ θ x u w := by
  rw [B.screenLeg_derivative σ θ x i u,map_sub,map_add,map_smul,map_smul,_root_.sub_apply,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,B.spin_slice x i,
    B.normal_derivative σ θ x hu hw,((B.phase σ).form_symm x _ _).trans hw,smul_zero,add_zero,
    smul_eq_mul]

/-- The normal has length one and its components in the common frame are at most one. -/
theorem normal_unit_slice : form B.g x (B.V σ θ x) (B.V σ θ x) = 1 := (B.phase σ).unit x θ

theorem normalComp_le (i : Fin 3) : |B.normalComp σ θ i x| ≤ 1 := by
  refine (sq_le_one_iff_abs_le_one _).mp ?_
  rw [← B.normal_unit_slice σ θ x,← parseval_frame (g := form B.g x) (E := fun i => B.E i x)
    (B.ortho x) (B.V σ θ x)]
  exact Finset.single_le_sum (f := fun i => form B.g x (B.V σ θ x) (B.E i x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The components of W are at most its length. -/
theorem comp_abs_le (v : planeAt θ) (l : Fin 3) : |B.comp σ θ v l x| ≤
    √(form B.g x (B.W σ θ v x) (B.W σ θ v x)) := by
  refine Real.abs_le_sqrt ?_
  rw [← parseval_frame (g := form B.g x) (E := fun i => B.E i x) (B.ortho x) (B.W σ θ v x)]
  exact Finset.single_le_sum (f := fun i => form B.g x (B.W σ θ v x) (B.E i x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)

end CapBackground

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (y : R₂)

set_option quotPrecheck false in
local notation "𝔵" => D.capFace σ θ c y
set_option quotPrecheck false in
local notation "𝔰" => capScreen (D.leaf σ θ c) (D.graph σ θ) c y

/-- The projected frame in the frame of the leaf. -/
theorem leg_expand (i : Fin 3) :
    ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) • 𝔰 b = D.screenLeg σ θ i 𝔵 := by
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
    (D.section_expand σ θ c y (D.screenLeg_normal σ θ 𝔵 i))
  rw [D.screenLeg_pair σ θ 𝔵 i (D.screen_normal σ θ c y b)]

/-- The derivative of `N^i` on the screen. -/
theorem normalComp_derivative (i : Fin 3) (a : Fin 2) :
    fderiv ℝ (D.normalComp σ θ i) 𝔵 (𝔰 a) =
      ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.bend σ θ 𝔵 (𝔰 a) (𝔰 b) +
        spin (form D.g 𝔵) (fun j => D.E j 𝔵) (fun I => D.spatialArray I 𝔵) i (𝔰 a)
          (D.V σ θ 𝔵) := by
  have h₁ : fderiv ℝ (D.normalComp σ θ i) 𝔵 (𝔰 a) =
      form D.g 𝔵 (chartNabla (form D.g) (D.V σ θ) 𝔵 (𝔰 a)) (D.E i 𝔵) +
        form D.g 𝔵 (D.V σ θ 𝔵) (chartNabla (form D.g) (D.E i) 𝔵 (𝔰 a)) :=
    D.metric_on.vector_compatible (mem_univ 𝔵) (𝔰 a)
      ((D.V_smooth σ θ).differentiable (by simp) 𝔵) ((D.smooth_E i).differentiable (by simp) 𝔵)
  have hE : D.E i 𝔵 = ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) • 𝔰 b +
      D.normalComp σ θ i 𝔵 • D.V σ θ 𝔵 := by
    rw [D.leg_expand σ θ c y i,CapBackground.screenLeg,sub_add_cancel]
  have h₂ : form D.g 𝔵 (chartNabla (form D.g) (D.V σ θ) 𝔵 (𝔰 a)) (D.E i 𝔵) =
      ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.bend σ θ 𝔵 (𝔰 a) (𝔰 b) := by
    conv_lhs => rw [hE,map_add,map_smul,D.normal_derivative_unit σ θ 𝔵,smul_zero,add_zero,map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul,smul_eq_mul,D.normal_derivative σ θ 𝔵 (D.screen_normal σ θ c y a)
      (D.screen_normal σ θ c y b)]
  rw [h₁,h₂,(D.phase σ).form_symm 𝔵 (D.V σ θ 𝔵),D.spin_slice 𝔵 i]

/-- The components of `d_Pw_i` in the frame of the leaf. -/
theorem component_screen (v : planeAt θ) (i : Fin 3) (a : Fin 2) :
    D.compD σ θ v i 𝔵 ![𝔰 a] =
    ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.shear σ θ v 𝔵 ![𝔰 a,𝔰 b] -
      D.comp σ θ v i 𝔵 * D.kappa σ θ 𝔵 ![𝔰 a] -
      ∑ b, form D.g 𝔵 (D.W σ θ v 𝔵) (𝔰 a) *
        (form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.zeta σ θ 𝔵 ![𝔰 b]) -
      (∑ b, form D.g 𝔵 (D.W σ θ v 𝔵) (𝔰 b) *
          (D.normalComp σ θ i 𝔵 * D.chi σ θ 𝔵 ![𝔰 a,𝔰 b]) +
        ∑ b, form D.g 𝔵 (D.W σ θ v 𝔵) (𝔰 b) *
          (D.normalComp σ θ i 𝔵 * D.second σ θ 𝔵 ![𝔰 a,𝔰 b])) +
      ∑ I : Fin 3 × Fin 3, form D.g 𝔵 (D.E I.1 𝔵) (𝔰 a) *
        (D.comp σ θ v I.2 𝔵 * D.spatialArray (I.1,I.2,i) 𝔵) := by
  let H := D.phase σ
  have h₀ := D.component_cap σ θ v 𝔵 i (D.screen_normal σ θ c y a)
  have hW : form D.g 𝔵 (D.W σ θ v 𝔵) (D.V σ θ 𝔵) = 0 :=
    (H.form_symm 𝔵 _ _).trans (H.W_normal 𝔵 θ v)
  have hw := D.section_expand σ θ c y hW
  have h₁ : D.shear σ θ v 𝔵 ![𝔰 a,H.proj 𝔵 θ (D.E i 𝔵)] =
      ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.shear σ θ v 𝔵 ![𝔰 a,𝔰 b] := by
    change form D.g 𝔵 (H.U 𝔵 θ v (𝔰 a)) (D.screenLeg σ θ i 𝔵) = _
    rw [← D.leg_expand σ θ c y i,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₂ : D.zeta σ θ 𝔵 ![H.proj 𝔵 θ (D.E i 𝔵)] =
      ∑ b, form D.g 𝔵 (D.E i 𝔵) (𝔰 b) * D.zeta σ θ 𝔵 ![𝔰 b] := by
    change H.zeta 𝔵 θ (D.screenLeg σ θ i 𝔵) = _
    rw [← D.leg_expand σ θ c y i,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₃ : D.chi σ θ 𝔵 ![𝔰 a,D.W σ θ v 𝔵] =
      ∑ b, form D.g 𝔵 (D.W σ θ v 𝔵) (𝔰 b) * D.chi σ θ 𝔵 ![𝔰 a,𝔰 b] := by
    change H.chi 𝔵 θ (𝔰 a) (D.W σ θ v 𝔵) = _
    conv_lhs => rw [← hw,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have h₄ : D.second σ θ 𝔵 ![𝔰 a,D.W σ θ v 𝔵] =
      ∑ b, form D.g 𝔵 (D.W σ θ v 𝔵) (𝔰 b) * D.second σ θ 𝔵 ![𝔰 a,𝔰 b] := by
    change (form D.k 𝔵).bilinearComp (H.proj 𝔵 θ) (H.proj 𝔵 θ) (𝔰 a) (D.W σ θ v 𝔵) = _
    conv_lhs => rw [← hw,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
  have hc : D.compD σ θ v i 𝔵 ![𝔰 a] = fderiv ℝ (D.comp σ θ v i) 𝔵 (𝔰 a) :=
    congrArg (fderiv ℝ (D.comp σ θ v i) 𝔵) (H.proj_eq 𝔵 θ (D.screen_normal σ θ c y a))
  rw [h₁,h₂,h₃,h₄,H.form_symm 𝔵 (𝔰 a) (D.W σ θ v 𝔵)] at h₀
  simp only [H.form_symm 𝔵 (𝔰 a) (D.E _ 𝔵)] at h₀
  refine hc.trans (h₀.trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three]
  ring

end CapData
end Curvature.Optical.Alignment
