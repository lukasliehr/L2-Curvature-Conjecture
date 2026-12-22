import Curvature.Optical.ParallelFrame.Algebra
import Curvature.Optical.ParallelFrame.Evolution
import Curvature.Optical.ParallelFrame.Ray

/-!
# Uniform comparison along a transported section

For `st:fd096-1:frame-evolution` the integral of the intrinsic
length controls the change of each column and each metric component.
The constants use only the plane comparison and the initial bound.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X time)
open Sharp.Frame (Basis₂ basis SlabField)
open Heat.Plane (Comparable Mat)
open Sobolev (axis)

variable {s Λ : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → X →L[ℝ] X}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂} {K : SlabField 0 2}

def size (P : ℝ → Comparable Λ) (K : SlabField 0 2) (z : ℝ × X) :=
  length (P z.1) z.2 (K z)

def kStar (s : ℝ) (P : ℝ → Comparable Λ) (K : SlabField 0 2) (x : X) :=
  ∫ t, size P K (t,x) ∂time s

def entries (K : SlabField 0 2) (z : ℝ × X) : Mat :=
  Matrix.of fun i j => bilinear (K z) (axis i) (axis j)

def metric (P : ℝ → Comparable Λ) (z : ℝ × X) := (P z.1).matrix z.2

theorem size_nonneg (P : ℝ → Comparable Λ) (K : SlabField 0 2) (z : ℝ × X) :
    0 ≤ size P K z := Real.sqrt_nonneg _

theorem on_ray {F : Type*} [TopologicalSpace F] {f : ℝ × X → F}
    (hc : ContinuousOn f (strip s)) (x : X) :
    ContinuousOn (fun t => f (t,x)) (Icc 0 s) :=
  hc.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem metric_derivative
    (hg : ∀ t ∈ Icc 0 s, ∀ x v w, HasDerivWithinAt (fun r => (P r).g x v w)
      (2 * bilinear (K (t,x)) v w) (Icc 0 s) t)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    HasDerivWithinAt (fun r => metric P (r,x)) ((2:ℝ) • entries K (t,x)) (Icc 0 s) t :=
  matrix_derivative fun i j => hg t ht x (axis i) (axis j)

namespace Evolution

variable (d : Evolution s P A e₀ e)
    (hc : ContinuousOn (fun z : ℝ × X => (P z.1).g z.2) (strip s))
    (ha : ∀ z ∈ strip s, ∀ v w : X, (P z.1).g z.2 (A z v) w = bilinear (K z) v w)
include d

theorem orthogonal {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    Observer.OrthoFrame ((P t).g x).toBilinForm (e t x) :=
  d.ortho t ht x

include hc ha in
theorem size_continuous : ContinuousOn (size P K) (strip s) := by
  let f (z : ℝ × X) i j := (P z.1).g z.2 (A z (e z.1 z.2 i)) (e z.1 z.2 j)
  have he (z) (hz : z ∈ strip s) :
      size P K z = Real.sqrt (∑ i, ∑ j, (f z i j)^2) := by
    have hh := length_sq (d.orthogonal hz.1 z.2) (K z)
    simp only [← ha z hz] at hh
    exact (Real.sqrt_sq (size_nonneg P K z)).symm.trans (congrArg Real.sqrt hh)
  have hf (i j) : ContinuousOn (fun z => f z i j) (strip s) :=
    (hc.clm_apply (d.connection.continuousOn.clm_apply (d.smooth i).continuousOn)).clm_apply
      (d.smooth j).continuousOn
  exact (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hf i j).pow 2).sqrt.congr he

include hc ha in
theorem kStar_le {h : ℝ} (hs : s ≤ 1) (hh : 0 ≤ h)
    {n : ℝ × X → ℝ} {χ : SlabField 0 2}
    (hn : ContinuousOn n (strip s)) (hb : ∀ z ∈ strip s, n z ∈ Ioc 0 Λ)
    (he : ∀ z ∈ strip s, K z = n z • χ z) (hq : Sharp.Q s (size P χ) ≤ ENNReal.ofReal h)
    (x : X) : kStar s P K x ≤ Λ*h := by
  have hK := d.size_continuous hc ha
  have he' (z) (hz : z ∈ strip s) : size P K z = n z * size P χ z := by
    unfold size
    rw [he z hz,length_smul (d.orthogonal hz.1 z.2),abs_of_pos (hb z hz).1]
  have hχ : ContinuousOn (size P χ) (strip s) := by
    refine (hK.div hn fun z hz => (hb z hz).1.ne').congr fun z hz => ?_
    rw [Pi.div_apply,he' z hz,mul_div_cancel_left₀ _ (hb z hz).1.ne']
  have hi := (on_ray hχ x).integrableOn_Icc (μ := volume)
  have hi' := (on_ray hK x).integrableOn_Icc (μ := volume)
  refine (integral_mono_ae hi' (hi.const_mul Λ) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hz : (t,x) ∈ strip s := ⟨ht,mem_univ _⟩
    rw [he' _ hz]
    exact mul_le_mul_of_nonneg_right (hb _ hz).2 (size_nonneg _ _ _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ray_le ⟨d.duration,hs⟩ hh hχ hq x) (P 0).pos.le

include hc ha in
theorem frame_change {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    ‖matrix e (t,x) - matrix e (0,x)‖ ≤ 2 * (Λ * kStar s P K x) := by
  have hK := on_ray (d.size_continuous hc ha) x
  have hp (r : ℝ) (_hr : r ∈ Icc 0 s) := size_nonneg P K (r,x)
  have hi : 0 ≤ kStar s P K x := integral_nonneg (fun _ => size_nonneg _ _ _)
  apply frobenius_le (mul_nonneg (P 0).pos.le hi)
  intro i j
  have hv := (on_ray d.connection.continuousOn x).clm_apply
    (on_ray (d.smooth j).continuousOn x)
  have h := increment ht (P 0).pos.le hK hp
    (u := fun r => e r x j) (v := fun r => -(A (r,x) (e r x j)))
    (fun r hr => d.derivative r hr x j) hv.neg (fun r hr => by
      rw [norm_neg]
      exact raised_column (d.orthogonal hr x) (ha (r,x) ⟨hr,mem_univ _⟩) j)
  rw [Matrix.sub_apply,matrix,matrix,Tensor.transition_apply,Tensor.transition_apply,← map_sub,
    Basis.dualBasis_apply]
  exact (PiLp.norm_apply_le (e t x j - e 0 x j) i).trans h

include hc ha in
theorem metric_change
    (hg : ∀ t ∈ Icc 0 s, ∀ x v w, HasDerivWithinAt (fun r => (P r).g x v w)
      (2 * bilinear (K (t,x)) v w) (Icc 0 s) t)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    ‖metric P (t,x) - metric P (0,x)‖ ≤ 2 * (2*Λ * kStar s P K x) := by
  have hK := on_ray (d.size_continuous hc ha) x
  have hp (r : ℝ) (_hr : r ∈ Icc 0 s) := size_nonneg P K (r,x)
  have hi : 0 ≤ kStar s P K x := integral_nonneg (fun _ => size_nonneg _ _ _)
  have := (P 0).pos
  apply frobenius_le (by positivity)
  intro i j
  have hv : ContinuousOn (fun r => 2 * bilinear (K (r,x)) (axis i) (axis j)) (Icc 0 s) := by
    have hl := ((on_ray hc x).clm_apply ((on_ray d.connection.continuousOn x).clm_apply
      (continuousOn_const (c := axis i)))).clm_apply (continuousOn_const (c := axis j))
    exact (hl.const_mul 2).congr fun r hr => congrArg (2 * ·)
      (ha (r,x) ⟨hr,mem_univ _⟩ _ _).symm
  have h := increment ht (by positivity : 0 ≤ 2*Λ) hK hp
    (u := fun r => (P r).g x (axis i) (axis j))
    (fun r hr => hg r hr x (axis i) (axis j)) hv (fun r hr => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (section_entry (d.orthogonal hr x) _ _ _) (by norm_num))
  exact h

end Evolution

end Curvature.Optical.ParallelFrame
