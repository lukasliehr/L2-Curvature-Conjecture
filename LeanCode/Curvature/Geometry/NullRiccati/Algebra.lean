import Curvature.Geometry.TwoScreen

/-!
# Trace and trace-free parts in the null Riccati equation

The algebra is on the canonical projected extensions. Equality of
their components in one orthonormal screen basis gives equality on
all ambient arguments.
-/

open Module
noncomputable section

namespace Curvature.Optical.Screen
open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Screen V} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_terms (s : Screen V) (F G H : Tensor V 0 2) (d : ℝ) :
    s.trace (-F - d • G - H) = -s.trace F - d * s.trace G - s.trace H := by
  simp only [trace,map_sub,map_neg,map_smul,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem tf_terms (s : Screen V) (F G H : Tensor V 0 2) (d : ℝ) :
    s.traceFree (-F - d • G - H) = -s.traceFree F - d • s.traceFree G - s.traceFree H := by
  simp only [traceFree,trace_terms,map_sub,map_neg,map_smul]
  module

theorem tf_projected (h : s.Valid) (F : Tensor V 0 2) :
    s.projectForm 2 (s.traceFree F) = s.traceFree F := by
  simp only [traceFree,metric,map_sub,map_smul,h.projectForm_projectForm]

theorem tf_zero {F : Tensor V 0 2} (he : s.projectForm 2 F = F) (ht : s.trace F = 0) :
    s.traceFree F = F := by
  rw [traceFree,he,ht,zero_smul,smul_zero,sub_zero]

omit [DecidableEq ι] in
theorem projected_ext (h : s.Valid) (e : Basis ι ℝ s.plane) {F G : Tensor V 0 2}
    (hf : s.projectForm 2 F = F) (hg : s.projectForm 2 G = G)
    (he : ∀ i j, bilinear F (e i) (e j) = bilinear G (e i) (e j)) : F = G := by
  have hh (x y : s.plane) : bilinear F x y = bilinear G x y := by
    rw [← e.sum_repr x,← e.sum_repr y]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
      LinearMap.sum_apply,LinearMap.smul_apply,he]
  apply Optical.ext
  intro X
  rw [← hf,← hg,value_projectForm,value_projectForm,value_two,value_two]
  exact hh (h.project (X 0)) (h.project (X 1))

theorem trace_square (h : s.Valid) (F : Tensor V 0 2)
    (hs : ∀ x y : s.plane, bilinear F x y = bilinear F y x) :
    s.trace (s.square F) = metricPair s.flat 0 2 (s.projectForm 2 F) (s.projectForm 2 F) := by
  obtain ⟨e,he⟩ := h.ortho
  rw [h.trace_sum he,h.normSq_sum he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.square_sum he]
  exact Finset.sum_congr rfl fun j _ => by rw [hs (e j) (e i),sq]

private def array (e : Basis (Fin 2) ℝ s.plane) (F : Tensor V 0 2) : TwoScreen.Array₂ :=
  fun i j => bilinear F (e i) (e j)

private theorem tf_array (h : s.Valid) (hd : finrank ℝ V = 4) {e : Basis (Fin 2) ℝ s.plane}
    (he : Observer.OrthoFrame s.gamma e) (F : Tensor V 0 2) :
    array e (s.traceFree F) = TwoScreen.tf (array e F) := by
  funext i j
  have hg : bilinear s.metric (e i) (e j) = if i = j then 1 else 0 := by
    rw [metric_apply,s.proj_eq (e i).property,s.proj_eq (e j).property]
    exact he i j
  simp only [array,TwoScreen.tf,TwoScreen.tr,traceFree,hd,h.trace_sum he]
  rw [bilinear_apply]
  unfold value
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change value (s.projectForm 2 F) ![(e i).val,(e j).val] -
    (((4-2 : ℕ) : ℝ)⁻¹ * (_ * value s.metric ![(e i).val,(e j).val])) = _
  rw [value_projectForm,value_two,value_two]
  simp only [Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    s.proj_eq (e i).property,s.proj_eq (e j).property,hg]
  norm_num [mul_assoc]

theorem two_screen (h : s.Valid) (hd : finrank ℝ V = 4) (F : Tensor V 0 2) :
    metricPair s.flat 0 2 (s.projectForm 2 F) (s.projectForm 2 F) =
        1/2 * (s.trace F)^2 + metricPair s.flat 0 2
          (s.projectForm 2 (s.traceFree F)) (s.projectForm 2 (s.traceFree F)) ∧
    s.traceFree (s.square F) = s.trace F • s.traceFree F := by
  have ho := h.ortho
  rw [hd,show 4-2 = (2:ℕ) from rfl] at ho
  obtain ⟨e,he⟩ := ho
  have hs : array e (s.square F) = TwoScreen.sq (array e F) :=
    funext fun i => funext fun j => h.square_sum he F (e i) (e j)
  constructor
  · rw [h.normSq_sum he,h.normSq_sum he,h.trace_sum he]
    have hn := TwoScreen.norm_identity (array e F)
    rw [← tf_array h hd he] at hn
    exact hn
  · apply projected_ext h e (tf_projected h _) (by rw [map_smul,tf_projected h])
    intro i j
    rw [bilinear_apply (s.trace F • _),value,map_smul,smul_eq_mul]
    change array e (s.traceFree (s.square F)) i j = s.trace F * value (s.traceFree F) _
    rw [tf_array h hd he,hs,TwoScreen.square_identity,← tf_array h hd he,h.trace_sum he,
      ← bilinear_apply]
    rfl

end Curvature.Optical.Screen
