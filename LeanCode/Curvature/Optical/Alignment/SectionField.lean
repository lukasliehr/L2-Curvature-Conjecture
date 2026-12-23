import Curvature.Optical.Alignment.NormalCap

/-!
# Tangent fields along a section of a single slice

For Lemmas `st:fd115-3:normal-coefficients` and `st:fd115-3:gradients` at `S = 0`. Let Y be a smooth
field of the slice which is orthogonal to the unit normal of the sections. The covector `Y♭` read in
the labels of a section is smooth, and the components of its section derivative in the frame of the
leaf are the values `g(∇_{e_a}Y,e_b)` of the derivative on the slice.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open InducedConnection (InChart project project_pair)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open ScreenRules (chartNabla)
open Sharp.Frame (Leaf Regular Word components spatialGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

local instance : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))

/-- The slice metric is nonnegative. -/
theorem CapBackground.form_nonneg (B : CapBackground Λ) (x u : Space) : 0 ≤ form B.g x u u := by
  by_cases hu : u = 0
  · rw [hu,map_zero]
  · exact ((B.phase Optical.NormalData.plus).form_pos x hu).le

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The leaf frame with the unit normal is an orthonormal frame of the slice. -/
theorem section_frame (y : R₂) : let s := capScreen (D.leaf σ θ c) (D.graph σ θ) c y
    let E : Fin 3 → Space := ![s 0,s 1,D.V σ θ (D.capFace σ θ c y)]
    ∀ i l, form D.g (D.capFace σ θ c y) (E i) (E l) = if i = l then 1 else 0 := by
  intro s E i l
  have hs (a : Fin 2) : form D.g (D.capFace σ θ c y) (D.V σ θ (D.capFace σ θ c y)) (s a) = 0 :=
    ((D.phase σ).form_symm _ _ _).trans (D.screen_normal σ θ c y a)
  fin_cases i <;> fin_cases l
  · exact D.screen_ortho σ θ c y 0 0
  · exact D.screen_ortho σ θ c y 0 1
  · exact D.screen_normal σ θ c y 0
  · exact D.screen_ortho σ θ c y 1 0
  · exact D.screen_ortho σ θ c y 1 1
  · exact D.screen_normal σ θ c y 1
  · exact hs 0
  · exact hs 1
  · exact (D.phase σ).unit _ θ

/-- A vector orthogonal to the unit normal in the frame of the leaf. -/
theorem section_expand (y : R₂) {W : Space}
    (hW : form D.g (D.capFace σ θ c y) W (D.V σ θ (D.capFace σ θ c y)) = 0) :
    ∑ a, form D.g (D.capFace σ θ c y) W (capScreen (D.leaf σ θ c) (D.graph σ θ) c y a) •
      capScreen (D.leaf σ θ c) (D.graph σ θ) c y a = W := by
  have h := expand_frame (D.section_frame σ θ c y) W
  rw [Fin.sum_univ_three] at h
  change form D.g _ W (capScreen (D.leaf σ θ c) (D.graph σ θ) c y 0) • _ +
    form D.g _ W (capScreen (D.leaf σ θ c) (D.graph σ θ) c y 1) • _ +
      form D.g _ W (D.V σ θ (D.capFace σ θ c y)) • _ = W at h
  rw [hW,zero_smul,add_zero] at h
  rw [Fin.sum_univ_two]
  exact h

/-! ### Tangent fields -/

section Tangent
variable (Y : Space → Space)

/-- The tangential part of a field in the labels of the section. -/
def planarField (y : R₂) : R₂ := project (fderiv ℝ (D.capFace σ θ c) y) ((D.leaf σ θ c).P.g y)
  (form D.g (D.capFace σ θ c y)) (Y (D.capFace σ θ c y))

/-- The covector `Y♭` on the section, in the labels y. -/
def faceFlat : R₂ → Tensor R₂ 0 1 := capPlane (D.graph σ θ) c fun x =>
  Optical.AngularGeometry.one (form D.g x (Y x))

theorem faceFlat_list (y : R₂) (w : Word (0+1)) : (D.leaf σ θ c).list (D.faceFlat σ θ c Y) y w =
    form D.g (D.capFace σ θ c y) (Y (D.capFace σ θ c y))
      (capScreen (D.leaf σ θ c) (D.graph σ θ) c y (w 0)) :=
  components_along (Optical.AngularGeometry.one
    (form D.g (D.graph σ θ (c,y)) (Y (D.graph σ θ (c,y)))))
    ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂)) ((D.leaf σ θ c).e y) w

theorem faceFlat_planar (y : R₂) (w : Word (0+1)) :
    (D.leaf σ θ c).list (D.faceFlat σ θ c Y) y w =
      (D.leaf σ θ c).P.g y (D.planarField σ θ c Y y) ((D.leaf σ θ c).e y (w 0)) := by
  rw [D.faceFlat_list,planarField,
    project_pair ((D.leaf σ θ c).P.chart.invertible y (mem_univ y)),D.capFace_deriv]
  rfl

variable {Y} (hY : ContDiff ℝ ∞ Y)
include hY

theorem planarField_smooth : ContDiff ℝ ∞ (D.planarField σ θ c Y) :=
  (contDiffOn_univ.mp (D.chart_face σ θ c).smooth_project).clm_apply
    (hY.comp (D.capFace_smooth σ θ c))

theorem faceFlat_regular : Regular (D.faceFlat σ θ c Y) :=
  ((D.leaf σ θ c).smooth_iff _).mpr <| (contDiff_piLp 2).mpr fun w =>
    contDiffOn_univ.mp <| ContDiffOn.congr (contDiffOn_univ.mpr
      (((D.leaf σ θ c).P.smooth.clm_apply (D.planarField_smooth σ θ c hY)).clm_apply
        ((D.leaf σ θ c).smooth (w 0)))) fun y _ => D.faceFlat_planar σ θ c Y y w

variable (hN : ∀ y, form D.g (D.capFace σ θ c y) (Y (D.capFace σ θ c y))
  (D.V σ θ (D.capFace σ θ c y)) = 0)
include hN

omit hY in
/-- A field orthogonal to the normal is tangent to the section. -/
theorem planarField_tangent (y : R₂) : fderiv ℝ (D.capFace σ θ c) y (D.planarField σ θ c Y y) =
    Y (D.capFace σ θ c y) := by
  let e := (D.leaf σ θ c).e y
  let W := Y (D.capFace σ θ c y)
  let a (i : Fin 2) : ℝ := form D.g (D.capFace σ θ c y) W
    (capScreen (D.leaf σ θ c) (D.graph σ θ) c y i)
  have hz : fderiv ℝ (D.capFace σ θ c) y (∑ i, a i • e i) = W := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (D.section_expand σ θ c y (hN y))
    rw [map_smul,D.capFace_deriv]
    rfl
  have hp := (D.chart_face σ θ c).project_tangent (mem_univ y) (∑ i, a i • e i)
  rw [hz] at hp
  exact (congrArg _ hp).trans hz

/-- The covariant derivative along the section, tested with the frame. -/
theorem planarField_pair (y u w : R₂) :
    (D.leaf σ θ c).P.g y (fderiv ℝ (D.planarField σ θ c Y) y u +
      Chart.christoffel (D.leaf σ θ c).P.g y u (D.planarField σ θ c Y y)) w =
        form D.g (D.capFace σ θ c y) (chartNabla (form D.g) Y (D.capFace σ θ c y)
          (fderiv ℝ (D.capFace σ θ c) y u)) (fderiv ℝ (D.capFace σ θ c) y w) := by
  have hd := (D.planarField_smooth σ θ c hY).differentiable (by simp) y
  have he : (fun y => fderiv ℝ (D.capFace σ θ c) y (D.planarField σ θ c Y y)) =
      Y ∘ D.capFace σ θ c := funext (D.planarField_tangent σ θ c hN)
  have h₁ : fderiv ℝ (Y ∘ D.capFace σ θ c) y u =
      fderiv ℝ Y (D.capFace σ θ c y) (fderiv ℝ (D.capFace σ θ c) y u) :=
    DFunLike.congr_fun (((hY.differentiable (by simp) _).hasFDerivAt.comp y
      ((D.capFace_smooth σ θ c).differentiable (by simp) y).hasFDerivAt).fderiv) u
  rw [(D.chart_face σ θ c).vector_along (mem_univ y) hd u,
    project_pair ((D.leaf σ θ c).P.chart.invertible y (mem_univ y)),he,h₁,
    D.planarField_tangent σ θ c hN y]
  rfl

/-- The components of the section derivative of `Y♭` are those of the derivative on the slice. -/
theorem faceFlat_derivative (y u : R₂) (w : Word (0+1)) :
    components ((D.leaf σ θ c).e y) 0 1
      (Sharp.Frame.spatial (D.leaf σ θ c).P (D.faceFlat σ θ c Y) y u) w =
      form D.g (D.capFace σ θ c y) (chartNabla (form D.g) Y (D.capFace σ θ c y)
        (fderiv ℝ (D.capFace σ θ c) y u))
          (fderiv ℝ (D.capFace σ θ c) y ((D.leaf σ θ c).e y (w 0))) := by
  let L := D.leaf σ θ c
  let Z := D.planarField σ θ c Y
  have hF := D.faceFlat_regular σ θ c hY
  have hZ := (D.planarField_smooth σ θ c hY).differentiable (by simp) y
  have h₁ := L.component_identity hF y u w
  have h₂ : fderiv ℝ (L.list (D.faceFlat σ θ c Y)) y u w =
      fderiv ℝ (fun y => L.P.g y (Z y) (L.e y (w 0))) y u := by
    have hd := (((L.smooth_iff _).mp hF).differentiable (by simp) y).hasFDerivAt
    have h := ((EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+1) →L[ℝ] ℝ).hasFDerivAt.comp y
      hd).fderiv
    have he : (EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+1) →L[ℝ] ℝ) ∘
        L.list (D.faceFlat σ θ c Y) = fun y => L.P.g y (Z y) (L.e y (w 0)) :=
      funext fun y => D.faceFlat_planar σ θ c Y y w
    rw [he] at h
    exact (DFunLike.congr_fun h u).symm
  have h₃ := L.P.chart.vector_compatible (mem_univ y) u hZ
    ((L.smooth (w 0)).differentiable (by simp) y)
  have h₄ : L.P.g y (Z y) (fderiv ℝ (fun y => L.e y (w 0)) y u +
      Chart.christoffel L.P.g y u (L.e y (w 0))) =
        ∑ k, L.omega y u k (w 0) * L.P.g y (Z y) (L.e y k) := by
    change L.P.g y (Z y) (Sharp.Frame.frameGradient L.P L.e y u (w 0)) = _
    conv_lhs => rw [← (L.e y).sum_repr (Sharp.Frame.frameGradient L.P L.e y u (w 0)),map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,L.omega_coord]
  have h₅ : ∑ i, ∑ k, L.omega y u k (w i) *
      L.list (D.faceFlat σ θ c Y) y (Function.update w i k) =
        ∑ k, L.omega y u k (w 0) * L.P.g y (Z y) (L.e y k) := by
    refine (Fintype.sum_eq_single (0 : Fin (0+1)) fun i hi =>
      absurd (Subsingleton.elim i 0) hi).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [D.faceFlat_planar,Function.update_self]
  rw [h₂,h₃,h₄,h₅] at h₁
  exact (add_right_cancel h₁).symm.trans (D.planarField_pair σ θ c hY hN y u _)

/-- The length of the section derivative of `Y♭` in the frame of the leaf. -/
theorem faceFlat_rows (y : R₂) : let s := capScreen (D.leaf σ θ c) (D.graph σ θ) c y
    ‖(D.leaf σ θ c).list (spatialGradient (D.leaf σ θ c).P (D.faceFlat σ θ c Y)) y‖ =
      √(∑ a, ∑ b, form D.g (D.capFace σ θ c y)
        (chartNabla (form D.g) Y (D.capFace σ θ c y) (s a)) (s b) ^ 2) := by
  intro s
  let L := D.leaf σ θ c
  have hF := D.faceFlat_regular σ θ c hY
  have h₁ (a : Fin 2) : ‖L.derivative (L.list (D.faceFlat σ θ c Y)) y (L.e y a)‖ ^ 2 =
      ∑ b, form D.g (D.capFace σ θ c y)
        (chartNabla (form D.g) Y (D.capFace σ θ c y) (s a)) (s b) ^ 2 := by
    rw [← L.spatial_apply hF,EuclideanSpace.norm_sq_eq,
      ← (Equiv.funUnique (Fin (0+1)) (Fin 2)).symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [D.faceFlat_derivative σ θ c hY hN,Real.norm_eq_abs,sq_abs,D.capFace_deriv,D.capFace_deriv]
    rfl
  rw [← Real.sqrt_sq (norm_nonneg _),derivative_rows L hF y,Finset.sum_congr rfl fun a _ => h₁ a]

end Tangent
end CapData
end Curvature.Optical.Alignment
