import Curvature.Geometry.OpticalBasic

/-!
# Parallelism of the screen metric

The first identity of `st:fd010-2:screen-trace`. Test the projected
covariant derivative on two local smooth vectors in the screen.
The derivative direction remains an arbitrary ambient field.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {F : Field E M 0 2}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 3000

theorem gamma_screen (_hp : p ∈ U) {x y : TangentSpace I p}
    (hx : x ∈ (s.fibre p).plane) (hy : y ∈ (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.gamma p) x y = g p x y := by
  letI := tangent_finite I p
  rw [s.gamma_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy]

private theorem derivative_gamma_test (b : Basis ι ℝ E) (hp : p ∈ U)
    (Z : TangentField E M) {X Y : TangentField E M} (hX : s.IsVector X) (hY : s.IsVector Y) :
    letI := tangent_finite I p
    bilinear (s.derivative b Z s.gamma p) (X p) (Y p) = 0 := by
  letI := tangent_finite I p
  let V : Fin 2 → TangentField E M := ![X,Y]
  have hV (i) : s.IsVector (V i) := by
    fin_cases i
    · exact hX
    · exact hY
  have he : (fun q => value (s.gamma q) (fun i => V i q)) =ᶠ[𝓝 p]
      (fun q => g q (X q) (Y q)) := by
    filter_upwards [s.isOpen.eventually_mem hp] with q hq
    letI := tangent_finite I q
    rw [value_two]
    exact s.gamma_screen hq (hX.2 q hq) (hY.2 q hq)
  have hc : Curvature.act Z (fun q => value (s.gamma q) (fun i => V i q)) p =
      Curvature.act Z (fun q => g q (X q) (Y q)) p :=
    DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  have hh := s.derivative_value hp (s.isForm_gamma b) Z hV
  rw [hc,s.vector_pair hX hY hp,Fin.sum_univ_two] at hh
  simp only [value_two,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),V,Matrix.cons_val_zero,
    Matrix.cons_val_one] at hh
  have hx : s.vectorDerivative Z X p ∈ (s.fibre p).plane := (s.validAt hp).proj_mem _
  have hy : s.vectorDerivative Z Y p ∈ (s.fibre p).plane := (s.validAt hp).proj_mem _
  rw [s.gamma_screen hp hx (hY.2 p hp),s.gamma_screen hp (hX.2 p hp) hy,sub_self] at hh
  exact hh

theorem derivative_gamma (b : Basis ι ℝ E) (hp : p ∈ U) (Z : TangentField E M) :
    s.derivative b Z s.gamma p = 0 := by
  letI := tangent_finite I p
  apply Optical.ext
  intro v
  let x := (s.validAt hp).project (v 0)
  let y := (s.validAt hp).project (v 1)
  obtain ⟨A,ha,haU,X,hpa,hX,hx⟩ := s.local_extension hp x
  obtain ⟨B,hb,hbU,Y,hpb,hY,hy⟩ := s.local_extension hp y
  let r := s.restrict (ha.inter hb) (inter_subset_left.trans haU)
  have hx' : r.IsVector X := ⟨hX.1.mono inter_subset_left,fun q hq => hX.2 q hq.1⟩
  have hy' : r.IsVector Y := ⟨hY.1.mono inter_subset_right,fun q hq => hY.2 q hq.2⟩
  have hh := r.derivative_gamma_test b (p := p) ⟨hpa,hpb⟩ Z hx' hy'
  rw [hx,hy] at hh
  have hm : s.projectForm (s.derivative b Z s.gamma) p = s.derivative b Z s.gamma p :=
    (s.validAt hp).projectForm_projectForm _
  rw [← hm,s.projectForm_value,value_two]
  have h0 : value (0 : Tensor (TangentSpace I p) 0 2) v = 0 := map_zero (evaluate Fin.elim0 v)
  rw [h0]
  exact hh

end Curvature.Optical.ScreenField
