import Curvature.Coulomb.Initial.SlabCurvature
import Curvature.Initial.FirstOrder.Metric.Array

/-!
# The pointwise curvature estimate in a normal chart

For `st:fd038-2:geometry`. At a point of a maximal vacuum slab with `½I ≤ g`, every component of
the coordinate Ricci tensor is at most `C(|D²g| + |Dg|²)` and every component of the spacetime
curvature in an adapted orthonormal frame is at most
`C(|D²g| + |Dg|² + |Dk| + |Dg||k| + |k|²)`. The constant is absolute.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form IsMetricOn christoffel ricci)
open Connection.Temporal (shape shapeTrace entriesL slab_chart leaf_smooth)
open NormalFoliation (slice square)
open Optical
open Optical.NormalData (Event)
open Sobolev (classicalGradient)
open Initial.FirstOrder.Metric (op_le_gradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

section Gradients

variable {F : X → Form X} {x : X}

theorem gradient_form (hF : DifferentiableAt ℝ F x) (u v z : X) : |fderiv ℝ F x u v z| ≤
    ‖classicalGradient (fun y => entriesL (F y)) x‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
  have he : entriesL (fderiv ℝ F x u) = fderiv ℝ (fun y => entriesL (F y)) x u :=
    (DFunLike.congr_fun (entriesL.hasFDerivAt.comp x hF.hasFDerivAt).fderiv u).symm
  refine (form_le _ v z).trans ?_
  rw [he]
  have h := ((fderiv ℝ (fun y => entriesL (F y)) x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (op_le_gradient _ x) (norm_nonneg u))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg v)) (norm_nonneg z)

/-- The pairing of a gradient with a vector. -/
theorem gradient_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Sobolev.Gradient 3 E) (v : X) : ‖∑ j, v j • p j‖ ≤ ‖v‖ * ‖p‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sobolev.gradient_norm_sq,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem gradient_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → E}
    (hG : ContDiff ℝ ∞ G) (x u v : X) : ‖fderiv ℝ (fderiv ℝ G) x u v‖ ≤
      ‖classicalGradient (classicalGradient G) x‖ * ‖u‖ * ‖v‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hg : DifferentiableAt ℝ (classicalGradient G) x :=
    ((Elliptic.classicalGradient_smooth hG).differentiable (by simp)) x
  have hc (j : Fin 3) : HasFDerivAt (fun y => classicalGradient G y j)
      ((PiLp.proj 2 (fun _ : Fin 3 => E) j).comp (fderiv ℝ (classicalGradient G) x)) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) j).hasFDerivAt.comp x hg.hasFDerivAt
  have he : (fun y => fderiv ℝ G y v) = fun y => ∑ j, v j • classicalGradient G y j := by
    funext y
    conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h₁ := Chart.hasFDerivAt_eval hd.hasFDerivAt v
  rw [he] at h₁
  have h₂ := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hc j).const_smul (v j)
  have h := DFunLike.congr_fun (h₁.unique h₂) u
  simp only [ContinuousLinearMap.flip_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,PiLp.proj_apply] at h
  rw [h]
  refine (gradient_pair _ v).trans ?_
  have h := ((fderiv ℝ (classicalGradient G) x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (op_le_gradient _ x) (norm_nonneg u))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans_eq (by ring)

theorem gradient_form_second (hF : ContDiff ℝ ∞ F) (x u v z y : X) :
    |fderiv ℝ (fderiv ℝ F) x u v z y| ≤
      ‖classicalGradient (classicalGradient fun y => entriesL (F y)) x‖ *
        ‖u‖ * ‖v‖ * ‖z‖ * ‖y‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hG : ContDiff ℝ ∞ fun y => entriesL (F y) := entriesL.contDiff.comp hF
  have hd' : DifferentiableAt ℝ (fderiv ℝ fun y => entriesL (F y)) x :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h₁ := entriesL.hasFDerivAt.comp x (Chart.hasFDerivAt_eval hd.hasFDerivAt v)
  have h₂ := (Chart.hasFDerivAt_eval hd'.hasFDerivAt v).congr_of_eventuallyEq
    (f₁ := entriesL ∘ fun y => fderiv ℝ F y v) (.of_forall fun y =>
      (DFunLike.congr_fun (entriesL.hasFDerivAt.comp y
        ((hF.differentiable (by simp)) y).hasFDerivAt).fderiv v).symm)
  have h : entriesL (fderiv ℝ (fderiv ℝ F) x u v) =
      fderiv ℝ (fderiv ℝ fun y => entriesL (F y)) x u v := DFunLike.congr_fun (h₁.unique h₂) u
  refine (form_le _ z y).trans ?_
  rw [h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gradient_second hG x u v)
    (norm_nonneg z)) (norm_nonneg y)

end Gradients

section Point

variable {J : Time.Domain} (P : SlabMetric J)

/-- The matrix `(g_ab)` of the leaf at time t. -/
def leafGram (t : ℝ) (x : X) : Mat₃ := entriesL (P.h (t,x))

/-- The matrix `(k_ab)` of the leaf at time t. -/
def leafSecond (t : ℝ) (x : X) : Mat₃ := entriesL (shape P (t,x))

/-- The quantity `|D²g| + |Dg|² + |Dk| + |Dg||k| + |k|²`. -/
def curvatureSize (G K : X → Mat₃) (x : X) : ℝ :=
  ‖classicalGradient (classicalGradient G) x‖ + ‖classicalGradient G x‖ ^ 2 +
    ‖classicalGradient K x‖ + ‖classicalGradient G x‖ * ‖K x‖ + ‖K x‖ ^ 2

/-- The second form is smooth up to the time faces. -/
theorem shape_smooth : Bel.ChartSmooth P.slab (shape P) := fun _ hw => by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  exact ⟨NormalFoliation.k n (blockMetric n h),U,B.block.isOpen,hU,B.block.k_smooth,B.second_eq⟩

variable {P} {w : Event} (hw : w ∈ P.slab)
include hw

theorem leaf_metric_smooth : ContDiff ℝ ∞ (slice P.h w.1) :=
  leaf_smooth (slab_chart.mp P.smooth_h) fun _ => ⟨hw.1,mem_univ _⟩

theorem leaf_shape_smooth : ContDiff ℝ ∞ (slice (shape P) w.1) :=
  leaf_smooth (shape_smooth P) fun _ => ⟨hw.1,mem_univ _⟩

theorem leaf_metric_on : IsMetricOn (slice P.h w.1) univ :=
  CoordinateDensity.metric_on (Coulomb.Leaf.riemannian P ⟨w.1,hw.1⟩)

variable (hl : ∀ v, (1/2:ℝ) * ‖v‖ ^ 2 ≤ P.h w v v)
include hl

theorem leaf_sizes : Sizes (slice P.h w.1) w.2 ‖classicalGradient (leafGram P w.1) w.2‖
    ‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ where
  lower := hl
  first := gradient_form ((leaf_metric_smooth hw).differentiable (by simp) _)
  second := gradient_form_second (leaf_metric_smooth hw) _
  first_nonneg := norm_nonneg _
  second_nonneg := norm_nonneg _

theorem secondDerivative_le (u v y : X) : |secondDerivative P w u v y| ≤
    (‖classicalGradient (leafSecond P w.1) w.2‖ + 6 * (‖classicalGradient (leafGram P w.1) w.2‖ *
      ‖leafSecond P w.1 w.2‖)) * (‖u‖ * ‖v‖ * ‖y‖) := by
  have hc := christoffel_le (leaf_metric_on hw) (mem_univ w.2) (leaf_sizes hw hl)
  have h₁ : |fderiv ℝ (slice (shape P) w.1) w.2 u v y| ≤
      ‖classicalGradient (leafSecond P w.1) w.2‖ * ‖u‖ * ‖v‖ * ‖y‖ :=
    gradient_form ((leaf_shape_smooth hw).differentiable (by simp) w.2) u v y
  have h₂ : |shape P w (christoffel (slice P.h w.1) w.2 u v) y| ≤ ‖leafSecond P w.1 w.2‖ *
      (3 * ‖classicalGradient (leafGram P w.1) w.2‖ * ‖u‖ * ‖v‖) * ‖y‖ :=
    (form_le _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc u v)
      (norm_nonneg _)) (norm_nonneg y))
  have h₃ : |shape P w v (christoffel (slice P.h w.1) w.2 u y)| ≤ ‖leafSecond P w.1 w.2‖ *
      ‖v‖ * (3 * ‖classicalGradient (leafGram P w.1) w.2‖ * ‖u‖ * ‖y‖) :=
    (form_le _ _ _).trans (mul_le_mul_of_nonneg_left (hc u y) (by positivity))
  have e₁ := abs_le.mp h₁
  have e₂ := abs_le.mp h₂
  have e₃ := abs_le.mp h₃
  rw [secondDerivative,abs_le]
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

/-- `|k²(u,v)| ≤ 2|k|²|u||v|`. -/
theorem square_le (u v : X) : |square P.h (shape P) w u v| ≤
    2 * ‖leafSecond P w.1 w.2‖ ^ 2 * (‖u‖ * ‖v‖) := by
  have hi := Coulomb.Leaf.metric_invertible P ⟨w.1,hw.1⟩ w.2
  have hy : ‖NormalFoliation.shape P.h (shape P) w v‖ ≤ 2 * (‖leafSecond P w.1 w.2‖ * ‖v‖) := by
    refine (leaf_sizes hw hl).vector_le (by positivity) ?_
    have h : P.h w (NormalFoliation.shape P.h (shape P) w v) = shape P w v :=
      hi.self_apply_inverse _
    change P.h w (NormalFoliation.shape P.h (shape P) w v) _ ≤ _
    rw [h]
    exact (le_abs_self _).trans (form_le (shape P w) v _)
  rw [NormalFoliation.square_apply]
  refine (form_le (shape P w) u _).trans ((mul_le_mul_of_nonneg_left hy
    (by positivity)).trans_eq ?_)
  change ‖leafSecond P w.1 w.2‖ * ‖u‖ * _ = _
  ring

/-- The coordinate Ricci tensor needs only the metric. -/
theorem leaf_ricci_le (u v : X) : |ricci (slice P.h w.1) w.2 u v| ≤
    (18 * ‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ +
      90 * ‖classicalGradient (leafGram P w.1) w.2‖ ^ 2) * (‖u‖ * ‖v‖) :=
  ricci_le (leaf_metric_on hw) (mem_univ _) (leaf_sizes hw hl) (P.h_pos hw) u v

omit hw hl in
theorem shape_le (u v : X) : |shape P w u v| ≤ ‖leafSecond P w.1 w.2‖ * ‖u‖ * ‖v‖ :=
  form_le (shape P w) u v

/-- The all-spatial block, by Gauss. -/
theorem gauss_le (u v z y : X) : |slabValue P w (0,u) (0,v) (0,z) (0,y)| ≤
    (3 * ‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ +
      15 * ‖classicalGradient (leafGram P w.1) w.2‖ ^ 2 + 2 * ‖leafSecond P w.1 w.2‖ ^ 2) *
        (‖u‖ * ‖v‖ * ‖z‖ * ‖y‖) := by
  have h₁ := curvature_le (leaf_metric_on hw) (mem_univ w.2) (leaf_sizes hw hl) u v z y
  have h₂ (p q r t : X) : |shape P w p q * shape P w r t| ≤
      ‖leafSecond P w.1 w.2‖ ^ 2 * (‖p‖ * ‖q‖ * ‖r‖ * ‖t‖) := by
    rw [abs_mul]
    exact (mul_le_mul (shape_le p q) (shape_le r t) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have h₃ := h₂ u z v y
  have h₄ := h₂ u y v z
  rw [slab_gauss hw]
  refine (abs_add_le _ _).trans ((add_le_add h₁ ((abs_sub _ _).trans
    (add_le_add h₃ h₄))).trans_eq ?_)
  ring

/-- The one-normal block, by Codazzi. -/
theorem codazzi_le (u v z : X) : |slabValue P w (0,u) (0,v) (0,z) (P.T w)| ≤
    (2 * ‖classicalGradient (leafSecond P w.1) w.2‖ +
      12 * (‖classicalGradient (leafGram P w.1) w.2‖ * ‖leafSecond P w.1 w.2‖)) *
        (‖u‖ * ‖v‖ * ‖z‖) := by
  rw [slab_codazzi hw]
  refine (abs_sub _ _).trans ((add_le_add (secondDerivative_le hw hl v u z)
    (secondDerivative_le hw hl u v z)).trans_eq ?_)
  ring

/-- The block with two normals, by the contracted Gauss equation. -/
theorem electric_le (hv : P.lorentzian.toSmoothMetric.Vacuum)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (u v : X) :
    |slabValue P w (P.T w) (0,u) (P.T w) (0,v)| ≤
      (18 * ‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ +
        90 * ‖classicalGradient (leafGram P w.1) w.2‖ ^ 2 + 2 * ‖leafSecond P w.1 w.2‖ ^ 2) *
          (‖u‖ * ‖v‖) := by
  rw [slab_electric hw hv hm]
  refine (abs_sub _ _).trans ((add_le_add (leaf_ricci_le hw hl u v)
    (square_le hw hl u v)).trans_eq ?_)
  ring

omit hw hl in
private theorem scale_le {x c N M q : ℝ} (h : x ≤ c * N) (hN : N ≤ M) (hc : 0 ≤ c)
    (hq : c * M ≤ q) : x ≤ q :=
  h.trans ((mul_le_mul_of_nonneg_left hN hc).trans hq)

/-- Every component of the spacetime curvature in an adapted orthonormal frame. -/
theorem frame_components_le (hv : P.lorentzian.toSmoothMetric.Vacuum)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) {f : Fin 4 → Event} {e : Fin 3 → X}
    (h₀ : f 0 = P.T w) (hs : ∀ i : Fin 3, f i.succ = (0,e i)) (he : ∀ i, P.h w (e i) (e i) = 1)
    (μ ν α β : Fin 4) : |slabValue P w (f μ) (f ν) (f α) (f β)| ≤
      270 * curvatureSize (leafGram P w.1) (leafSecond P w.1) w.2 := by
  have hE (i) : ‖e i‖ ≤ 3/2 := by
    have h := hl (e i)
    rw [he] at h
    nlinarith [norm_nonneg (e i)]
  have two (i j) : ‖e i‖ * ‖e j‖ ≤ 9/4 :=
    (mul_le_mul (hE i) (hE j) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have three (i j k) : ‖e i‖ * ‖e j‖ * ‖e k‖ ≤ 27/8 :=
    (mul_le_mul (two i j) (hE k) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have four (i j k l) : ‖e i‖ * ‖e j‖ * ‖e k‖ * ‖e l‖ ≤ 81/16 :=
    (mul_le_mul (three i j k) (hE l) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hb := norm_nonneg (classicalGradient (classicalGradient (leafGram P w.1)) w.2)
  have ha := sq_nonneg ‖classicalGradient (leafGram P w.1) w.2‖
  have hk₁ := norm_nonneg (classicalGradient (leafSecond P w.1) w.2)
  have hk := sq_nonneg ‖leafSecond P w.1 w.2‖
  have hak := mul_nonneg (norm_nonneg (classicalGradient (leafGram P w.1) w.2))
    (norm_nonneg (leafSecond P w.1 w.2))
  refine components_le (R := fun μ ν α β => slabValue P w (f μ) (f ν) (f α) (f β))
    (fun _ _ _ _ => (slabValue_symmetries hw _ _ _ _).1)
    (fun _ _ _ _ => (slabValue_symmetries hw _ _ _ _).2.1)
    (fun _ _ _ _ => (slabValue_symmetries hw _ _ _ _).2.2) (fun i j k l => ?_)
    (fun i j k => ?_) (fun i j => ?_) μ ν α β
  · rw [hs,hs,hs,hs]
    exact scale_le (gauss_le hw hl (e i) (e j) (e k) (e l)) (four i j k l) (by linarith)
      (by rw [curvatureSize]; linarith)
  · rw [hs,hs,hs,h₀]
    exact scale_le (codazzi_le hw hl (e i) (e j) (e k)) (three i j k) (by linarith)
      (by rw [curvatureSize]; linarith)
  · rw [hs,hs,h₀]
    exact scale_le (electric_le hw hl hv hm (e i) (e j)) (two i j) (by linarith)
      (by rw [curvatureSize]; linarith)

end Point

end Curvature.Coulomb.Initial
