import Curvature.Optical.FixedFace.Cap.Coframe
import Curvature.Optical.FixedFace.Cap.Combination
import Curvature.Optical.FixedFace.Cap.CylinderForm

/-!
# The images of the adapted coframe in the cap bundles

For `st:fd109-1:energy-initial`. The fields k, `𝒦`, κ, `κ̄` and `δ-a_V` are the images of the
entries `k_ij`, `a_i` under five pointwise linear maps. So each of them is a combination of the
images of the coframe products, whose lengths are at most one and whose derivatives along a cut are
at most `4(|A|+|χ|+|k|+|a|)`. For `𝒦` the components are those of k in the frame `(V,e₁,e₂)`.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

namespace CapBundle

open Heat.Plane (X)
open ShortNull (flatHalf)

variable {K : ℝ} {ι : Type*} [Fintype ι] (B : CapBundle K ι)

/-- A combination of sections of length at most one, with signs in the coefficients. -/
theorem half_images {J : Type*} [Fintype J] {M : J → X → EuclideanSpace ℝ ι}
    (hM : ∀ j, ContDiff ℝ ∞ (M j)) (h₁ : ∀ j x, ‖M j x‖ ≤ 1) {G : X → ℝ}
    (h₂ : ∀ j x a, ‖B.gradient (M j) x a‖ ≤ G x) {b : ℝ} (hb : 0 ≤ b)
    (hG : eLpNorm G 4 B.plane.μ ≤ ENNReal.ofReal b) {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1)
    {g : J → X → ℝ} {f : X → EuclideanSpace ℝ ι}
    (hf : ∀ x, f x = ∑ j, (c j * g j x) • M j x) :
    B.half 2 f ≤ ENNReal.ofReal (mulCost K 1 (2 * b)) * ∑ j, flatHalf (g j) := by
  have hs (j : J) (x : X) : ‖(c j • M j) x‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ (hc j) (norm_nonneg _) (h₁ j x)
  have hd (j : J) : eLpNorm (B.gradient (c j • M j)) 4 B.plane.μ ≤ ENNReal.ofReal (2 * b) := by
    refine B.gradient_four (fun x a => ?_) hG
    rw [B.gradient_smul ((hM j).differentiable (by simp) x),PiLp.smul_apply,norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans (h₂ j x a)
  have h := B.half_sum (M := fun j => c j • M j) (fun j => contDiff_const.smul (hM j))
    zero_le_one hs (mul_nonneg zero_le_two hb) hd g
  refine (le_of_eq (congrArg (B.half 2) (funext fun x => ?_))).trans h
  rw [hf]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_smul,mul_comm]

end CapBundle

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)
open ShortNull (flatHalf)
open Tensor (metricNorm)

/-- A scalar on the slab as a tensor field of rank zero. -/
def slabScalar (f : ChartPoint → ℝ) (p : ChartPoint) : ChartSpace [×0]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ChartSpace) (f p)

theorem slabScalar_smooth {S : ℝ} {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (slabScalar f) (Lapse.slab S) :=
  (hf.smul (contDiffOn_const (c := ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => ChartSpace) (1:ℝ)))).congr fun p _ =>
      ContinuousMultilinearMap.ext fun _ => (mul_one (f p)).symm

private theorem array_unique {ι : Type*} [Fintype ι] [Unique ι] {P : ι → ℝ} {d : ℝ}
    (h : ∀ i, P i = d) : arrayNorm P = |d| := by
  rw [arrayNorm,Fintype.sum_unique,h,Real.sqrt_sq_eq_abs]

namespace Charts

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-! ## The directions along a cut -/

/-- The size `|A|+|χ|+|k|+|a|` on the face. -/
def coframeSize (z : Base) : ℝ := len B.spatial (C.faceIn v z) + C.turnSize v hs z

theorem cut_coordinates (hz : z ∈ D) (a : Fin 2) : ∃ x : Fin 3 → ℝ, arrayNorm x ≤ 1 ∧
    ((0:ℝ),screenFrame C v hs z a) = ∑ l, x l • B.e l.succ (C.faceIn v z) := by
  have hu : B.g (C.faceIn v z) (screenFrame C v hs z a) (screenFrame C v hs z a) = 1 :=
    ((screenFrame_pair C v hs hz).ortho a a).trans (if_pos rfl)
  exact unit_coordinates (C.face_mem v hs hz) hu ((face_splitting C v hs hz).symm z hz)

set_option maxRecDepth 4000 in
theorem face_axes (hz : z ∈ D) (a : Fin 2) :
    fderivWithin ℝ (C.faceIn v) D z (0,(𝓐).axes z a) = (0,screenFrame C v hs z a) :=
  C.faceIn_space v hs hz ((𝓐).axes z a)

theorem coframe_two (hz : z ∈ D) (a : Fin 2) (q : Fin 3 × Fin 3) :
    size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => two (coframePair B q y))
      (C.faceIn v z) (0,screenFrame C v hs z a)) ≤ 2 * len B.spatial (C.faceIn v z) := by
  obtain ⟨x,hx,h⟩ := C.cut_coordinates v hs hz a
  rw [h]
  exact coframePair_size B (C.face_mem v hs hz) hx q

theorem coframe_one (hz : z ∈ D) (a : Fin 2) (i : Fin 3) :
    size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed (fun y => one (coframe B i y))
      (C.faceIn v z) (0,screenFrame C v hs z a)) ≤ len B.spatial (C.faceIn v z) := by
  obtain ⟨x,hx,h⟩ := C.cut_coordinates v hs hz a
  rw [h]
  exact coframe_size B (C.face_mem v hs hz) hx i

/-! ## The restricted tensors and the cylinder forms -/

/-- The components of `θ^i ⊗ θ^j` in the frame `(V,e₁,e₂)`. -/
def pairEntries (q : Fin 3 × Fin 3) : X → EuclideanSpace ℝ (Fin 2 → Fin 3) :=
  (C.sliceFrame v hs ht).entries fun y => two (coframePair B q (C.faceIn v (t,y)))

theorem pairEntries_smooth (q : Fin 3 × Fin 3) : ContDiff ℝ ∞ (C.pairEntries v hs ht q) :=
  (C.sliceFrame v hs ht).entries_smooth (cut_smooth ht
    ((two_smooth (coframePair_smooth B q)).comp (C.faceIn_on v hs) (C.faceIn_maps v hs)))

theorem pairEntries_length (q : Fin 3 × Fin 3) (x : X) : ‖C.pairEntries v hs ht q x‖ = 1 :=
  (C.slice_length v hs ht _ x).trans
    (coframePair_length B (C.face_mem v hs (cut_mem ht x)) q)

theorem pairEntries_gradient (q : Fin 3 × Fin 3) (x : X) (a : Fin 2) :
    ‖(C.restricted v hs ht 2).gradient (C.pairEntries v hs ht q) x a‖ ≤
      2 * len B.spatial (C.faceIn v (t,x)) := by
  have hz := cut_mem ht x
  have he : ‖(C.restricted v hs ht 2).gradient (C.pairEntries v hs ht q) x a‖ =
      size (C.screenTriple v hs (t,x)) (nablaE B.toFramed (fun y => two (coframePair B q y))
        (C.faceIn v (t,x)) (0,screenFrame C v hs (t,x) a)) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
    rw [Real.norm_eq_abs,sq_abs]
    exact congrArg (· ^ 2) (C.slice_gradient v hs ht (two_smooth (coframePair_smooth B q)) x a I)
  rw [he,C.triple_size v hs hz]
  exact C.coframe_two v hs hz a q

theorem pairEntries_form (q : Fin 3 × Fin 3) (x : X) (a : Fin 2) :
    ‖(C.cylinderForms v hs ht).gradient (C.pairEntries v hs ht q) x a‖ ≤
      4 * C.coframeSize v hs (t,x) := by
  refine (C.form_gradient_le v hs ht _ x a).trans ?_
  rw [C.pairEntries_length v hs ht,mul_one]
  have h₁ := C.pairEntries_gradient v hs ht q x a
  have h₂ : √2 * len (secondEntries B) (C.faceIn v (t,x)) ≤ 2 * C.turnSize v hs (t,x) := by
    refine mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr one_le_two)) ?_ (len_nonneg _ _)
      zero_le_two
    exact (le_add_of_nonneg_right (len_nonneg _ _)).trans (C.fieldSize_turn v hs (t,x))
  have h₃ := len_nonneg B.spatial (C.faceIn v (t,x))
  have h₄ := C.turnSize_nonneg v hs (t,x)
  rw [coframeSize]
  linarith only [h₁,h₂,h₃,h₄]

theorem second_entries (x : X) :
    (C.sliceFrame v hs ht).entries (fun y => two (B.product.k (C.faceIn v (t,y)))) x =
      ∑ q, secondEntries B q (C.faceIn v (t,x)) • C.pairEntries v hs ht q x := by
  refine PiLp.ext fun I => ?_
  have h : (∑ q, secondEntries B q (C.faceIn v (t,x)) • C.pairEntries v hs ht q x) I =
      ∑ q, secondEntries B q (C.faceIn v (t,x)) * coframePair B q (C.faceIn v (t,x))
        (C.screenTriple v hs (t,x) (I 0)) (C.screenTriple v hs (t,x) (I 1)) := by
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
    rfl
  rw [h]
  change B.product.k (C.faceIn v (t,x)) (C.screenTriple v hs (t,x) (I 0))
    (C.screenTriple v hs (t,x) (I 1)) = _
  rw [second_coframe B (C.face_mem v hs (cut_mem ht x))]
  simp only [sum_apply,smul_apply,smul_eq_mul]

/-- The components of `𝒦` are the components of k. -/
theorem form_entries (x : X) : (C.ambientFrame v hs ht).mapEntries (C.sliceFrame v hs ht)
    (fun y => C.formMap v hs (𝓐).K (t,y)) x =
      (C.sliceFrame v hs ht).entries (fun y => two (B.product.k (C.faceIn v (t,y)))) x := by
  have hz := cut_mem ht x
  refine PiLp.ext fun I => ?_
  refine (C.link_metric v hs hz (C.formMap_link v hs (𝓐).K_spatial hz _)
    (C.spatialFrame_link v hs hz (I 1))).symm.trans ?_
  refine ((𝓐).K_pair (t,x) _ _ ((𝓐).spatialFrame_spatial (I 1) (t,x) hz)).trans ?_
  exact C.cylinder_k v hs hz (C.spatialFrame_link v hs hz (I 0)) (C.spatialFrame_link v hs hz (I 1))

/-! ## Section covectors -/

theorem section_gradient_length {F : SlabField 0 1} (hF : Smooth s F) (x : X) (a : Fin 2) :
    ‖(C.cotangent v hs ht).gradient
        ((C.sectionFrame v hs ht).entries fun y => form (F (t,y))) x a‖ =
      metricNorm ((𝓗).flat (t,x)) ((𝓗).cov F (0,(𝓐).axes (t,x) a) (t,x)) := by
  rw [norm_array (H := 𝓗) (C.plane_axes v hs (cut_mem ht x)),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) (C.section_gradient v hs ht hF x a I)

theorem section_entries_smooth {F : SlabField 0 1} (hF : Smooth s F) :
    ContDiff ℝ ∞ ((C.sectionFrame v hs ht).entries fun y => form (F (t,y))) :=
  (C.sectionFrame v hs ht).entries_smooth (cut_smooth ht (form_smooth hF))

/-! ## Scalars -/

theorem scalar_gradient_length {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) (x : X)
    (a : Fin 2) : ‖(C.restricted v hs ht 0).gradient ((C.sliceFrame v hs ht).entries fun y =>
        slabScalar f (C.faceIn v (t,y))) x a‖ =
      metricNorm ((𝓗).flat (t,x)) ((𝓗).cov (scalar fun z => f (C.faceIn v z))
        (0,(𝓐).axes (t,x) a) (t,x)) := by
  have hz := cut_mem ht x
  have hp := C.face_mem v hs hz
  have hR := slabScalar_smooth hf
  have hd := (C.faceIn_on v hs (t,x) hz).differentiableWithinAt (by simp)
  have hfd := (hf _ hp).differentiableWithinAt (by simp)
  let d : ℝ := fderivWithin ℝ f (Lapse.slab S) (C.faceIn v (t,x)) (0,screenFrame C v hs (t,x) a)
  have h₁ (I : Fin 0 → Fin 3) : (C.restricted v hs ht 0).gradient ((C.sliceFrame v hs ht).entries
      fun y => slabScalar f (C.faceIn v (t,y))) x a I = d := by
    refine (C.slice_gradient v hs ht hR x a I).trans ?_
    have h := nablaE_rule B hp ((hR _ hp).differentiableWithinAt (by simp))
      (Y := fun i : Fin 0 => i.elim0) (fun i => i.elim0) (0,screenFrame C v hs (t,x) a)
    rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
    exact (congrArg _ (Subsingleton.elim _ _)).trans h.symm
  have hF : Smooth s (scalar fun z => f (C.faceIn v z)) :=
    scalar_smooth (hf.comp (C.faceIn_on v hs) (C.faceIn_maps v hs))
  have h₂ (w : Fin 0 → Fin 2) : form ((𝓗).cov (scalar fun z => f (C.faceIn v z))
      (0,(𝓐).axes (t,x) a) (t,x)) ((𝓐).axes (t,x) ∘ w) = d := by
    rw [cov_const (𝓗) hF hz,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    simp only [form_scalar]
    have h := (hfd.hasFDerivWithinAt.comp (t,x) hd.hasFDerivWithinAt
      (C.faceIn_maps v hs)).fderivWithin (Charts.domain_unique hs _ hz)
    refine (DFunLike.congr_fun h _).trans ?_
    exact congrArg (fderivWithin ℝ f (Lapse.slab S) (C.faceIn v (t,x))) (C.face_axes v hs hz a)
  rw [norm_array (H := 𝓗) (C.plane_axes v hs hz),array_unique h₂,EuclideanSpace.norm_eq,
    Fintype.sum_unique,h₁,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

end Charts
end Curvature.Optical.FixedFace
