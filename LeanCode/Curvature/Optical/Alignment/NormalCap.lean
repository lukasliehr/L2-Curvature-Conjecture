import Curvature.Optical.Alignment.ComponentBoundCap
import Curvature.Optical.Alignment.CutEntries
import Curvature.Optical.InducedConnection.Chart

/-!
# The section derivative of the normal derivative on a single slice

Lemma `st:fd115-3:normal-coefficients` for `S = 0`. The field W is tangent to the sections, so its
section derivative is the tangential part of the derivative on the slice. Hence it is bounded by
the length of `∇W`, and its norm in `L²(dy)` by item 4 of the alignment data.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open InducedConnection (InChart project project_pair)
open Optical.AngularGeometry (one)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open ScreenRules (chartNabla)
open Sharp.Frame (Leaf Regular Word components spatialGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

local instance : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))

/-- Restriction of a bilinear form to two orthonormal vectors in both slots. -/
theorem two_bessel {g : Space →L[ℝ] Space →L[ℝ] ℝ} {E : Fin 3 → Space}
    (ho : ∀ i l, g (E i) (E l) = if i = l then 1 else 0) (hs : ∀ u v, g u v = g v u)
    (hp : ∀ u, 0 ≤ g u u) {e : Fin 2 → Space}
    (he : ∀ a b, g (e a) (e b) = if a = b then 1 else 0) (T : Space →L[ℝ] Space) :
    ∑ a, ∑ b, g (T (e a)) (e b) ^ 2 ≤ ∑ I : Fin 3 × Fin 3, g (T (E I.1)) (E I.2) ^ 2 := by
  have h₁ : ∑ a, ∑ b, g (T (e a)) (e b) ^ 2 ≤ ∑ a, ∑ j, g (T (e a)) (E j) ^ 2 :=
    Finset.sum_le_sum fun a _ => covector_bessel ho hs hp he (g (T (e a)))
  have h₂ : ∑ j, ∑ a, g (T (e a)) (E j) ^ 2 ≤ ∑ j, ∑ i, g (T (E i)) (E j) ^ 2 :=
    Finset.sum_le_sum fun j _ => covector_bessel ho hs hp he ((g.comp T).flip (E j))
  have h₃ : ∑ a, ∑ j, g (T (e a)) (E j) ^ 2 = ∑ j, ∑ a, g (T (e a)) (E j) ^ 2 :=
    Finset.sum_comm
  have h₄ : ∑ j, ∑ i, g (T (E i)) (E j) ^ 2 =
      ∑ I : Fin 3 × Fin 3, g (T (E I.1)) (E I.2) ^ 2 := by
    rw [Finset.sum_comm,Fintype.sum_prod_type]
  exact (h₁.trans h₃.le).trans (h₂.trans h₄.le)

/-- The covector field `W♭` on the slice. -/
def CapBackground.flatW (B : CapBackground Λ) (σ : Sign) (θ : Sphere) (v : planeAt θ) :
    Space → Space [×1]→L[ℝ] ℝ := fun x => one (form B.g x (B.W σ θ v x))

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ)

/-- The section of level c in the labels y. -/
def capFace (y : R₂) : Space := D.graph σ θ (c,y)

theorem capFace_smooth : ContDiff ℝ ∞ (D.capFace σ θ c) :=
  (D.graph σ θ).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem capFace_deriv (y w : R₂) :
    fderiv ℝ (D.capFace σ θ c) y w = fderiv ℝ (D.graph σ θ) (c,y) (0,w) := by
  have h := ((D.graph σ θ).contDiff.differentiable (by simp) (c,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y)
  exact DFunLike.congr_fun h.fderiv w

theorem chart_face : InChart (D.capFace σ θ c) (D.leaf σ θ c).P.g (form D.g) univ univ where
  source := (D.leaf σ θ c).P.chart
  target := D.metric_on
  smooth := (D.capFace_smooth σ θ c).contDiffOn
  mapsTo := mapsTo_univ _ _
  metric y _ u w := by
    rw [D.capFace_deriv,D.capFace_deriv]
    exact D.leaf_metric σ θ c y u w

/-- The field W in the labels of the section. -/
def planarW (y : R₂) : R₂ := project (fderiv ℝ (D.capFace σ θ c) y) ((D.leaf σ θ c).P.g y)
  (form D.g (D.capFace σ θ c y)) (D.W σ θ v (D.capFace σ θ c y))

theorem planarW_smooth : ContDiff ℝ ∞ (D.planarW σ θ c v) :=
  (contDiffOn_univ.mp (D.chart_face σ θ c).smooth_project).clm_apply
    ((D.W_smooth σ θ v).comp (D.capFace_smooth σ θ c))

/-- The field W is tangent to the section, since it is orthogonal to the normal. -/
theorem planarW_tangent (y : R₂) : fderiv ℝ (D.capFace σ θ c) y (D.planarW σ θ c v y) =
    D.W σ θ v (D.capFace σ θ c y) := by
  let x := D.capFace σ θ c y
  let e := (D.leaf σ θ c).e y
  let s := capScreen (D.leaf σ θ c) (D.graph σ θ) c y
  let W := D.W σ θ v x
  have hN : form D.g x W (D.V σ θ x) = 0 :=
    ((D.phase σ).form_symm x _ _).trans ((D.phase σ).W_normal x θ v)
  have ho : ∀ i l, form D.g x ((![s 0,s 1,D.V σ θ x] : Fin 3 → Space) i)
      ((![s 0,s 1,D.V σ θ x] : Fin 3 → Space) l) = if i = l then 1 else 0 := by
    have hs (a : Fin 2) : form D.g x (D.V σ θ x) (s a) = 0 :=
      ((D.phase σ).form_symm x _ _).trans (D.screen_normal σ θ c y a)
    intro i l
    fin_cases i <;> fin_cases l
    · exact D.screen_ortho σ θ c y 0 0
    · exact D.screen_ortho σ θ c y 0 1
    · exact D.screen_normal σ θ c y 0
    · exact D.screen_ortho σ θ c y 1 0
    · exact D.screen_ortho σ θ c y 1 1
    · exact D.screen_normal σ θ c y 1
    · exact hs 0
    · exact hs 1
    · exact (D.phase σ).unit x θ
  have h := expand_frame ho W
  have hz : fderiv ℝ (D.capFace σ θ c) y (form D.g x W (s 0) • e 0 + form D.g x W (s 1) • e 1) =
      W := by
    rw [D.capFace_deriv]
    have he : fderiv ℝ (D.graph σ θ) (c,y) (0,form D.g x W (s 0) • e 0 +
        form D.g x W (s 1) • e 1) = form D.g x W (s 0) • s 0 + form D.g x W (s 1) • s 1 := by
      have := map_add ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂))
        (form D.g x W (s 0) • e 0) (form D.g x W (s 1) • e 1)
      rw [map_smul,map_smul] at this
      exact this
    rw [he]
    rw [Fin.sum_univ_three] at h
    change form D.g x W (s 0) • s 0 + form D.g x W (s 1) • s 1 +
      form D.g x W (D.V σ θ x) • D.V σ θ x = W at h
    rwa [hN,zero_smul,add_zero] at h
  have hp := (D.chart_face σ θ c).project_tangent (mem_univ y)
    (form D.g x W (s 0) • e 0 + form D.g x W (s 1) • e 1)
  rw [hz] at hp
  change fderiv ℝ (D.capFace σ θ c) y (project (fderiv ℝ (D.capFace σ θ c) y)
    ((D.leaf σ θ c).P.g y) (form D.g x) W) = W
  exact (congrArg _ hp).trans hz

/-- The covector `W♭` on the section, in the labels y. -/
def faceW : R₂ → Tensor R₂ 0 1 := capPlane (D.graph σ θ) c (D.flatW σ θ v)

theorem faceW_list (y : R₂) (w : Word (0+1)) : (D.leaf σ θ c).list (D.faceW σ θ c v) y w =
    (D.leaf σ θ c).P.g y (D.planarW σ θ c v y) ((D.leaf σ θ c).e y (w 0)) := by
  refine (components_along (D.flatW σ θ v (D.graph σ θ (c,y)))
    ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂))
      ((D.leaf σ θ c).e y) w).trans ?_
  rw [planarW,project_pair ((D.leaf σ θ c).P.chart.invertible y (mem_univ y)),D.capFace_deriv]
  rfl

theorem faceW_regular : Regular (D.faceW σ θ c v) :=
  ((D.leaf σ θ c).smooth_iff _).mpr <| (contDiff_piLp 2).mpr fun w =>
    contDiffOn_univ.mp <| ContDiffOn.congr (contDiffOn_univ.mpr
      (((D.leaf σ θ c).P.smooth.clm_apply (D.planarW_smooth σ θ c v)).clm_apply
        ((D.leaf σ θ c).smooth (w 0)))) fun y _ => D.faceW_list σ θ c v y w

/-- The covariant derivative of W along the section, tested with the frame. -/
theorem planarW_pair (y u w : R₂) : (D.leaf σ θ c).P.g y (fderiv ℝ (D.planarW σ θ c v) y u +
    Chart.christoffel (D.leaf σ θ c).P.g y u (D.planarW σ θ c v y)) w =
      form D.g (D.capFace σ θ c y) ((D.phase σ).nabla (D.W σ θ v) (D.capFace σ θ c y)
        (fderiv ℝ (D.capFace σ θ c) y u)) (fderiv ℝ (D.capFace σ θ c) y w) := by
  have hY := (D.planarW_smooth σ θ c v).differentiable (by simp) y
  have he : (fun y => fderiv ℝ (D.capFace σ θ c) y (D.planarW σ θ c v y)) =
      D.W σ θ v ∘ D.capFace σ θ c := funext (D.planarW_tangent σ θ c v)
  have hd : fderiv ℝ (D.W σ θ v ∘ D.capFace σ θ c) y u =
      fderiv ℝ (D.W σ θ v) (D.capFace σ θ c y) (fderiv ℝ (D.capFace σ θ c) y u) :=
    DFunLike.congr_fun ((((D.W_smooth σ θ v).differentiable (by simp) _).hasFDerivAt.comp y
      ((D.capFace_smooth σ θ c).differentiable (by simp) y).hasFDerivAt).fderiv) u
  rw [(D.chart_face σ θ c).vector_along (mem_univ y) hY u,
    project_pair ((D.leaf σ θ c).P.chart.invertible y (mem_univ y)),he,hd,
    D.planarW_tangent σ θ c v y,D.nabla_flat σ _ (D.W_smooth σ θ v)]
  rfl

/-- The components of the section derivative of `W♭` are those of the derivative on the slice. -/
theorem faceW_derivative (y u : R₂) (w : Word (0+1)) :
    components ((D.leaf σ θ c).e y) 0 1
      (Sharp.Frame.spatial (D.leaf σ θ c).P (D.faceW σ θ c v) y u) w =
      form D.g (D.capFace σ θ c y) ((D.phase σ).nabla (D.W σ θ v) (D.capFace σ θ c y)
        (fderiv ℝ (D.capFace σ θ c) y u))
          (fderiv ℝ (D.capFace σ θ c) y ((D.leaf σ θ c).e y (w 0))) := by
  let L := D.leaf σ θ c
  let Y := D.planarW σ θ c v
  have hF := D.faceW_regular σ θ c v
  have hY := (D.planarW_smooth σ θ c v).differentiable (by simp) y
  have h₁ := L.component_identity hF y u w
  have h₂ : fderiv ℝ (L.list (D.faceW σ θ c v)) y u w =
      fderiv ℝ (fun y => L.P.g y (Y y) (L.e y (w 0))) y u := by
    have hd := (((L.smooth_iff _).mp hF).differentiable (by simp) y).hasFDerivAt
    have h := ((EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+1) →L[ℝ] ℝ).hasFDerivAt.comp y
      hd).fderiv
    have he : (EuclideanSpace.proj w : Sharp.Frame.ListSpace (0+1) →L[ℝ] ℝ) ∘
        L.list (D.faceW σ θ c v) = fun y => L.P.g y (Y y) (L.e y (w 0)) :=
      funext fun y => D.faceW_list σ θ c v y w
    rw [he] at h
    exact (DFunLike.congr_fun h u).symm
  have h₃ := L.P.chart.vector_compatible (mem_univ y) u hY
    ((L.smooth (w 0)).differentiable (by simp) y)
  have h₄ : L.P.g y (Y y) (fderiv ℝ (fun y => L.e y (w 0)) y u +
      Chart.christoffel L.P.g y u (L.e y (w 0))) =
        ∑ k, L.omega y u k (w 0) * L.P.g y (Y y) (L.e y k) := by
    change L.P.g y (Y y) (Sharp.Frame.frameGradient L.P L.e y u (w 0)) = _
    conv_lhs => rw [← (L.e y).sum_repr (Sharp.Frame.frameGradient L.P L.e y u (w 0)),map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,L.omega_coord]
  have h₅ : ∑ i, ∑ k, L.omega y u k (w i) *
      L.list (D.faceW σ θ c v) y (Function.update w i k) =
        ∑ k, L.omega y u k (w 0) * L.P.g y (Y y) (L.e y k) := by
    refine (Fintype.sum_eq_single (0 : Fin (0+1)) fun i hi =>
      absurd (Subsingleton.elim i 0) hi).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [D.faceW_list,Function.update_self]
  rw [h₂,h₃,h₄,h₅] at h₁
  exact (add_right_cancel h₁).symm.trans (D.planarW_pair σ θ c v y u _)

/-- The section derivative of W is bounded by the derivative on the slice. -/
theorem gradientW_le (y : R₂) : ‖(D.leaf σ θ c).list
    (spatialGradient (D.leaf σ θ c).P (D.faceW σ θ c v)) y‖ ≤
      D.lengthW σ θ v (D.graph σ θ (c,y)) := by
  let L := D.leaf σ θ c
  let x := D.graph σ θ (c,y)
  let s := capScreen L (D.graph σ θ) c y
  let T := (D.phase σ).nabla (D.W σ θ v) x
  have hF := D.faceW_regular σ θ c v
  have h₁ (a : Fin 2) : ‖L.derivative (L.list (D.faceW σ θ c v)) y (L.e y a)‖ ^ 2 =
      ∑ b, form D.g x (T (s a)) (s b) ^ 2 := by
    rw [← L.spatial_apply hF,EuclideanSpace.norm_sq_eq,
      ← (Equiv.funUnique (Fin (0+1)) (Fin 2)).symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [D.faceW_derivative σ θ c v,Real.norm_eq_abs,sq_abs,D.capFace_deriv,D.capFace_deriv]
    rfl
  have hp (u : Space) : 0 ≤ form D.g x u u := by
    by_cases hu : u = 0
    · rw [hu,map_zero]
    · exact ((D.phase σ).form_pos x hu).le
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [derivative_rows L hF y,Finset.sum_congr rfl fun a _ => h₁ a]
  refine (two_bessel (D.ortho x) ((D.phase σ).form_symm x) hp (D.screen_ortho σ θ c y) T).trans ?_
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ge

/-- The pointwise bound of W in the frame of the section. -/
theorem faceW_le (hv : ‖v‖ = 1) (y : R₂) :
    ‖(D.leaf σ θ c).list (D.faceW σ θ c v) y‖ ≤ K := by
  let x := D.graph σ θ (c,y)
  let s := capScreen (D.leaf σ θ c) (D.graph σ θ) c y
  have hp (u : Space) : 0 ≤ form D.g x u u := by
    by_cases hu : u = 0
    · rw [hu,map_zero]
    · exact ((D.phase σ).form_pos x hu).le
  refine le_trans ?_ (D.bounded σ θ v hv x)
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq,← (Equiv.funUnique (Fin (0+1)) (Fin 2)).symm.sum_comp]
  have h (a : Fin 2) : ‖(D.leaf σ θ c).list (D.faceW σ θ c v) y
      ((Equiv.funUnique (Fin (0+1)) (Fin 2)).symm a)‖ ^ 2 = form D.g x (D.W σ θ v x) (s a) ^ 2 := by
    rw [Real.norm_eq_abs,sq_abs]
    exact congrArg (· ^ 2) (components_along (D.flatW σ θ v (D.graph σ θ (c,y)))
      ((fderiv ℝ (D.graph σ θ) (c,y)).comp (ContinuousLinearMap.inr ℝ ℝ R₂))
        ((D.leaf σ θ c).e y) _)
  rw [Finset.sum_congr rfl fun a _ => h a,← parseval_frame (D.ortho x)]
  exact covector_bessel (D.ortho x) ((D.phase σ).form_symm x) hp (D.screen_ortho σ θ c y) _

/-- **Lemma** `st:fd115-3:normal-coefficients` for `S = 0`. The section derivative of W is bounded
in `L²(dy)`, and W is bounded. -/
theorem normal_slice (hv : ‖v‖ = 1) :
    eLpNorm ((D.leaf σ θ c).list (spatialGradient (D.leaf σ θ c).P (D.faceW σ θ c v))) 2 volume ≤
      ENNReal.ofReal (K*η) ∧
    ∀ y, ‖(D.leaf σ θ c).list (D.faceW σ θ c v) y‖ ≤ K :=
  ⟨(eLpNorm_mono_real (D.gradientW_le σ θ c v)).trans
    ((le_self_add.trans le_self_add).trans (D.angular σ θ c v hv)),D.faceW_le σ θ c v hv⟩

end CapData
end Curvature.Optical.Alignment
