import Curvature.AngularCutoff.Rotation.Isometry
import Curvature.Dispersive.TwoPoint.Basic
import Curvature.Optical.Alignment.Core

/-!
# Uniform pointwise isometries

Lemma `st:fd115-3:isometries`. At every point of the slab, or of the single slice, the matrix `O` of
the residual lemma and the orthonormal frame give the linear isometry `Qv = ∑(Ov)_iE_i`. For each
angle the face `c = v_σ(p,ω)` and the patch about the point itself contain the point, so the core
estimate bounds the components of `d_ωN[v] - Qv`. The spherical comparison lemma then bounds
`N - Qω`. The operator norm has the round length in the domain and the slice length in the target.
-/

open Module Set Manifold
open scoped ContDiff Manifold Matrix Real RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Rotation (angular_linear component_alignment)
open Coarea (vectorLength)
open Dispersive (angularD angularLength angularLength_le)
open Optical.NormalData (Event Sign)
open PhaseSlab.SliceTangent (form)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-- The error of `st:fd115-3:isometries` at one angle for a metric `g` on the slice at the point x.
It is the length of `N(ω) - Qω` plus the operator norm of `d_ωN - Q|_{T_ωS²}`, with the round length
in the domain and the length of g in the target. -/
def alignmentError (g : BilinearField 𝓘(ℝ,Space) Space) (x : Space) (N : Sphere → Space)
    (Q : Space →L[ℝ] Space) (θ : Sphere) : ℝ :=
  vectorLength g (p := x) (N θ - Q θ.val) +
    angularLength g (p := x) (angularD N θ - Q.comp (planeAt θ).subtypeL)

section Point
variable {g : BilinearField 𝓘(ℝ,Space) Space} {x : Space} {E : Fin 3 → Space}

/-- The components `g(u,E_i)` as a Euclidean vector. -/
def frameCoordinates (a : Space →L[ℝ] Space →L[ℝ] ℝ) (E : Fin 3 → Space) : Space →L[ℝ] Space :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Space).comp
    (ContinuousLinearMap.pi fun i => a.flip (E i))

theorem frameCoordinates_apply (a : Space →L[ℝ] Space →L[ℝ] ℝ) (E : Fin 3 → Space) (u : Space)
    (i : Fin 3) : frameCoordinates a E u i = a u (E i) := rfl

/-- The isometry `Qv = ∑(Ov)_iE_i`. -/
def frameMap (O : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → Space) : Space →L[ℝ] Space :=
  ∑ i, ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (Matrix.toEuclideanLin O).toContinuousLinearMap).smulRight (E i)

theorem frameMap_apply (O : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → Space) (v : Space) :
    frameMap O E v = ∑ i, (O *ᵥ v.ofLp) i • E i := by
  rw [frameMap,_root_.sum_apply]
  rfl

variable (ho : ∀ i l, form g x (E i) (E l) = if i = l then 1 else 0)
include ho

/-- The length of a vector is the Euclidean length of its components. -/
theorem frame_length (u : Space) :
    vectorLength g (p := x) u = ‖frameCoordinates (form g x) E u‖ := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ((parseval_frame ho u).symm.trans ?_)
  exact Finset.sum_congr rfl fun i _ => (sq_abs (form g x u (E i))).symm

theorem frameMap_coordinates (O : Matrix (Fin 3) (Fin 3) ℝ) (v : Space) :
    frameCoordinates (form g x) E (frameMap O E v) = WithLp.toLp 2 (O *ᵥ v.ofLp) := by
  refine PiLp.ext fun i => ?_
  rw [frameCoordinates_apply,frameMap_apply,map_sum,_root_.sum_apply,
    Finset.sum_eq_single i]
  · rw [map_smul,_root_.smul_apply,ho,if_pos rfl,smul_eq_mul,mul_one]
  · intro l _ hl
    rw [map_smul,_root_.smul_apply,ho,if_neg hl,smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

variable {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
include hO

/-- The map `Qv = ∑(Ov)_iE_i` is a linear isometry onto the tangent space with the metric g. -/
theorem frameMap_isometry (u w : Space) :
    form g x (frameMap O E u) (frameMap O E w) = ⟪u,w⟫ := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hO
  have h₁ : form g x (frameMap O E u) (frameMap O E w) =
      ∑ i, (O *ᵥ u.ofLp) i * (O *ᵥ w.ofLp) i := by
    conv_lhs => rw [frameMap_apply O E w,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * _) (congrArg (fun a : Space => a i) (frameMap_coordinates ho O u))
  rw [h₁]
  change (O *ᵥ u.ofLp) ⬝ᵥ (O *ᵥ w.ofLp) = _
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,h,Matrix.vecMul_one,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

/-- The spherical comparison lemma for the components in an orthonormal frame of a metric given at
one point. -/
theorem frame_alignment {N : Sphere → Space} (hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 N)
    (hn : ∀ θ, form g x (N θ) (N θ) = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ θ (v : planeAt θ), ‖v‖ = 1 → ∀ i,
      |form g x (angularD N θ v) (E i) - (O *ᵥ v.val.ofLp) i| ≤ δ) (θ : Sphere) :
    alignmentError g x N (frameMap O E) θ ≤ (1+π) * (√3*δ) := by
  let L := frameCoordinates (form g x) E
  have hL (θ : Sphere) (v : planeAt θ) :
      angularD (fun ν => L (N ν)) θ v = L (angularD N θ v) := angular_linear L (hN θ) v
  have h₁ (θ : Sphere) : ‖L (N θ)‖ = 1 := by
    rw [← frame_length ho]
    exact (congrArg Real.sqrt (hn θ)).trans Real.sqrt_one
  have h₂ (θ : Sphere) (v : planeAt θ) (hv : ‖v‖ = 1) :
      ‖angularD (fun ν => L (N ν)) θ v - WithLp.toLp 2 (O *ᵥ v.val.ofLp)‖ ≤ √3*δ := by
    rw [hL,EuclideanSpace.norm_eq,← Real.sqrt_sq hδ,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin 3, δ^2) (by simp))
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd θ v hv i) 2
  obtain ⟨h₃,h₄⟩ := component_alignment hO
    (L.contDiff.contMDiff.comp hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 fun ν => L (N ν)) h₁ h₂ θ
  have h₅ : vectorLength g (p := x) (N θ - frameMap O E θ.val) ≤ π * (√3*δ) := by
    refine (frame_length ho (N θ - frameMap O E θ.val)).trans_le ?_
    rw [map_sub,frameMap_coordinates ho]
    exact h₃
  have h₆ : angularLength g (p := x)
      (angularD N θ - (frameMap O E).comp (planeAt θ).subtypeL) ≤ √3*δ := by
    refine angularLength_le _ (mul_nonneg (Real.sqrt_nonneg _) hδ) fun v => ?_
    refine (frame_length ho (angularD N θ v - frameMap O E v.val)).trans_le ?_
    rw [map_sub,frameMap_coordinates ho,← hL]
    exact h₄ v
  rw [alignmentError]
  linarith

end Point

/-- The slice metric at the time t as a metric on `ℝ³`. -/
def Background.sliceMetric (B : Background Λ S) (t : ℝ) : BilinearField 𝓘(ℝ,Space) Space :=
  fun x => B.datum.slab.slice (t,x)

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 S)
  (x : Space)
include ht

theorem frame_ortho (i l : Fin 3) : form (D.sliceMetric t) x (D.frame (t,x) i.succ).2
    (D.frame (t,x) l.succ).2 = if i = l then 1 else 0 :=
  D.spatial_ortho (Background.mem_slab (p := (t,x)) ht) i l

/-- The isometry at a point where the residual is bounded for all angles and directions. -/
theorem exists_isometry {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 → ∀ i,
      |D.residual σ θ O v i (t,x)| ≤ δ) :
    ∃ Q : Space →L[ℝ] Space, (∀ u w, D.T.slab.slice (t,x) (Q u) (Q w) = ⟪u,w⟫) ∧
      ∀ θ, alignmentError (D.sliceMetric t) x (D.T.V σ (t,x)) Q θ ≤ (1+π) * (√3*δ) := by
  have hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (D.T.V σ (t,x)) := fun ν =>
    (normal_angle D.T σ (p := (t,x)) ht ν).of_le (by simp)
  have hn : ∀ ν, form (D.sliceMetric t) x (D.T.V σ (t,x) ν) (D.T.V σ (t,x) ν) = 1 := fun ν =>
    D.T.V_unit (p := (t,x)) ht
  exact ⟨frameMap O fun i => (D.frame (t,x) i.succ).2,
    frameMap_isometry (D.frame_ortho ht x) hO,
    frame_alignment (D.frame_ortho ht x) hO hN hn hδ hd⟩

/-- Every point of the slab lies on the ray through its label on the face of its level. -/
theorem residual_point {O : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (θ : Sphere) (v : planeAt θ)
    (h : ∀ (c : ℝ) (y : R₂), D.X σ θ c t y = x → ∀ i, |D.residual σ θ O v i (t,x)| ≤ δ)
    (i : Fin 3) : |D.residual σ θ O v i (t,x)| ≤ δ := by
  obtain ⟨y,hy⟩ : x ∈ Set.range (D.X σ θ (D.T.v σ (t,x) θ) t) := by
    rw [((D.transported_face σ θ (D.T.v σ (t,x) θ)).2.2.1 t ht).2]
    rfl
  exact h _ y hy i

end SlabData

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (x : Space)

/-- The isometry on a single slice. -/
theorem exists_isometry {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 → ∀ i,
      |D.residual σ θ O v i x| ≤ δ) :
    ∃ Q : Space →L[ℝ] Space, (∀ u w, form D.g x (Q u) (Q w) = ⟪u,w⟫) ∧
      ∀ θ, alignmentError D.g x (fun ν => D.V σ ν x) Q θ ≤ (1+π) * (√3*δ) := by
  have hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (fun ν => D.V σ ν x) := fun ν =>
    ((D.phase σ).N_angle x ν).of_le (by simp)
  exact ⟨frameMap O fun i => D.E i x,frameMap_isometry (D.ortho x) hO,
    frame_alignment (D.ortho x) hO hN (fun ν => (D.phase σ).unit x ν) hδ hd⟩

theorem residual_point {O : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (θ : Sphere) (v : planeAt θ)
    (h : ∀ (c : ℝ) (y : R₂), D.graph σ θ (c,y) = x → ∀ i, |D.residual σ θ O v i x| ≤ δ)
    (i : Fin 3) : |D.residual σ θ O v i x| ≤ δ := by
  obtain ⟨y,hy⟩ : x ∈ Set.range (fun y => D.graph σ θ (D.v σ (x,θ),y)) := by
    rw [(D.initial_face σ θ (D.v σ (x,θ))).2.2.1]
    rfl
  exact h _ y hy i

end CapData

/-- **Lemma** `st:fd115-3:isometries`. The constant only depends on the profiles, `K` and `Λ`. At
every point and for each sign there is one linear isometry of the Euclidean space onto the tangent
space of the slice for all angles. -/
theorem pointwise_isometries (p : Heat.Profiles) (K Λ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η) (σ : Sign), ∀ t ∈ Icc 0 S, ∀ x : Space,
      ∃ Q : Space →L[ℝ] Space, (∀ u w, D.T.slab.slice (t,x) (Q u) (Q w) = ⟪u,w⟫) ∧
        ∀ θ : Sphere, alignmentError (D.sliceMetric t) x (D.T.V σ (t,x)) Q θ ≤ C * (√η+η)) ∧
    ∀ {η : ℝ} (D : CapData K Λ η) (σ : Sign) (x : Space),
      ∃ Q : Space →L[ℝ] Space, (∀ u w, form D.g x (Q u) (Q w) = ⟪u,w⟫) ∧
        ∀ θ : Sphere, alignmentError D.g x (fun ν => D.V σ ν x) Q θ ≤ C * (√η+η) := by
  obtain ⟨M,-,hS,hC⟩ := residual_rotation K Λ
  obtain ⟨M',hM,h₁,h₂⟩ := core_bound p K Λ M
  have hc {η : ℝ} (hη : 0 ≤ η) : (1+π) * (√3*(M'*(√η+η))) ≤
      max 1 ((1+π)*(√3*M')) * (√η+η) := by
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 ((1+π)*(√3*M')))
      (add_nonneg (Real.sqrt_nonneg _) hη))
    ring
  refine ⟨max 1 ((1+π)*(√3*M')),le_max_left _ _,?_,?_⟩
  · intro S η D σ t ht x
    obtain ⟨O,hO⟩ := hS D σ
    obtain ⟨Q,hQ,hd⟩ := D.exists_isometry σ ht x hO.1
      (mul_nonneg hM.le (add_nonneg (Real.sqrt_nonneg _) D.range.1)) fun θ v hv =>
        D.residual_point σ ht x θ v fun c y hy i => by
          have h := h₁ D σ O hO θ c v hv x y ⟨t,ht,by simp [hy]⟩ t ht i
          rwa [hy] at h
    exact ⟨Q,hQ,fun θ => (hd θ).trans (hc D.range.1)⟩
  · intro η D σ x
    obtain ⟨O,hO⟩ := hC D σ
    obtain ⟨Q,hQ,hd⟩ := D.exists_isometry σ x hO.1
      (mul_nonneg hM.le (add_nonneg (Real.sqrt_nonneg _) D.range.1)) fun θ v hv =>
        D.residual_point σ x θ v fun c y hy i => by
          have h := h₂ D σ O hO θ c v hv x y (by simp [hy]) i
          rwa [hy] at h
    exact ⟨Q,hQ,fun θ => (hd θ).trans (hc D.range.1)⟩

end Curvature.Optical.Alignment
