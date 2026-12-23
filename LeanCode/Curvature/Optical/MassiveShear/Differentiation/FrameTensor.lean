import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.MassiveShear.Differentiation.Carry

/-!
# Screen tensors with given components in a frame

For `st:a19-massive-shear:differentiation`. An element `(X,V)` of the fibre of the second block and
a frame of a cut give the tensors with the components of `Re X` and `Re iV`. The tensors do not
depend on the frame when the components are carried along, and they are screen tensors, the first
one symmetric and trace-free.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Curvature.Chart (Form)
open Massive (W₂)

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Form V) (E : Fin 2 → V)

/-- The tensor of rank two with the components `Re X_{ab}`. -/
def frameTwo (c : W₂) : V [×2]→L[ℝ] ℝ :=
  ∑ a, ∑ b, (c.ofLp.1.val ![a,b]).re • two ((g (E a)).smulRight (g (E b)))

/-- The tensor of rank one with the components `Re iV_a`. -/
def frameOne (c : W₂) : V [×1]→L[ℝ] ℝ := ∑ a, (Complex.I * c.ofLp.2 a).re • one (g (E a))

theorem frameTwo_apply (c : W₂) (m : Fin 2 → V) : frameTwo g E c m =
    ∑ a, ∑ b, (c.ofLp.1.val ![a,b]).re * (g (E a) (m 0) * g (E b) (m 1)) := by
  simp only [frameTwo,Fin.sum_univ_two]
  rfl

theorem frameOne_apply (c : W₂) (m : Fin 1 → V) :
    frameOne g E c m = ∑ a, (Complex.I * c.ofLp.2 a).re * g (E a) (m 0) := by
  simp only [frameOne,Fin.sum_univ_two]
  rfl

variable {E} {E' : Fin 2 → V} {R : Fin 2 → Fin 2 → ℝ}

/-- The covector components transform back with the rows. -/
private theorem rows_apply (h : FrameMatrix R) (hE : ∀ j, E' j = ∑ a, R a j • E a) (a : Fin 2)
    (w : V) : ∑ j, R a j * g (E' j) w = g (E a) w := by
  have h₁ (j : Fin 2) : g (E' j) w = ∑ b, R b j * g (E b) w := by
    rw [hE,map_sum,_root_.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul,smul_apply,smul_eq_mul]
  have h₂ : ∑ j, R a j * ∑ b, R b j * g (E b) w = ∑ b, (∑ j, R a j * R b j) * g (E b) w := by
    simp only [Fin.sum_univ_two]
    ring
  simp only [h₁]
  rw [h₂]
  simp only [h.rows,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The tensor of rank two does not depend on the frame. -/
theorem frameTwo_carry (h : FrameMatrix R) (hE : ∀ j, E' j = ∑ a, R a j • E a) (c : W₂) :
    frameTwo g E' (carry R c) = frameTwo g E c := by
  ext m
  rw [frameTwo_apply,frameTwo_apply]
  have h₁ (i j : Fin 2) : ((carry R c).ofLp.1.val ![i,j]).re =
      ∑ a, ∑ b, R a i * R b j * (c.ofLp.1.val ![a,b]).re := by
    rw [h.carry_tensor]
    simp only [Fin.sum_univ_two,Complex.add_re,Complex.smul_re,smul_eq_mul]
  simp only [h₁,← rows_apply g h hE]
  simp only [Fin.sum_univ_two]
  ring

/-- The tensor of rank one does not depend on the frame. -/
theorem frameOne_carry (h : FrameMatrix R) (hE : ∀ j, E' j = ∑ a, R a j • E a) (c : W₂) :
    frameOne g E' (carry R c) = frameOne g E c := by
  ext m
  rw [frameOne_apply,frameOne_apply]
  have h₁ (i : Fin 2) : (Complex.I * (carry R c).ofLp.2 i).re =
      ∑ a, R a i * (Complex.I * c.ofLp.2 a).re := by
    rw [FrameMatrix.carry_covector]
    simp only [Fin.sum_univ_two,Complex.real_smul,Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [h₁,← rows_apply g h hE]
  simp only [Fin.sum_univ_two]
  ring

end Algebra

section Screen

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (h : P.ScreenPair p θ e) (c : W₂)
include h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The components of the tensor of rank two. -/
theorem frameTwo_pair (i j : Fin 2) :
    frameTwo (D.metric p) e c ![e i,e j] = (c.ofLp.1.val ![i,j]).re := by
  rw [frameTwo_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,h.pair,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The components of the tensor of rank one. -/
theorem frameOne_pair (i : Fin 2) :
    frameOne (D.metric p) e c ![e i] = (Complex.I * c.ofLp.2 i).re := by
  rw [frameOne_apply]
  simp only [Matrix.cons_val_zero,h.pair,Fin.sum_univ_two]
  fin_cases i <;> simp

include hp hθ

private theorem metric_proj (a : Fin 2) (w : ℝ × E) :
    D.metric p (e a) (P.proj p θ w) = D.metric p (e a) w := by
  rw [← PositivePhase.proj_pair hp hθ,h.fix hp hθ]

theorem frameTwo_screen : AngularGeometry.pull (P.proj p θ) (frameTwo (D.metric p) e c) =
    frameTwo (D.metric p) e c := by
  ext m
  rw [pull_apply,frameTwo_apply,frameTwo_apply]
  simp only [metric_proj hp hθ h]

theorem frameOne_screen : AngularGeometry.pull (P.proj p θ) (frameOne (D.metric p) e c) =
    frameOne (D.metric p) e c := by
  ext m
  rw [pull_apply,frameOne_apply,frameOne_apply]
  simp only [metric_proj hp hθ h]

/-- The tensor of rank two is symmetric and trace-free. -/
theorem frameTwo_stf : (P.jet p θ).stf (frameTwo (D.metric p) e c) =
    frameTwo (D.metric p) e c := by
  have hT := frameTwo_screen hp hθ h c
  have h₁ : contr (P.jet p θ).g 0 0 (frameTwo (D.metric p) e c) ![] = 0 := by
    refine (contract_pair hp hθ h hT ![]).trans ?_
    have h₂ (b : Fin 2) : frameTwo (D.metric p) e c
        (Fin.cons (e b) (Fin.cons (e b) ![] : Fin 1 → ℝ × E) : Fin 2 → ℝ × E) =
          (c.ofLp.1.val ![b,b]).re := by
      have h₃ : (Fin.cons (e b) (Fin.cons (e b) ![] : Fin 1 → ℝ × E) : Fin 2 → ℝ × E) =
          ![e b,e b] := by
        funext i
        fin_cases i <;> rfl
      rw [h₃]
      exact frameTwo_pair h c b b
    refine (Finset.sum_congr rfl fun b _ => h₂ b).trans ?_
    rw [← Complex.re_sum]
    exact congrArg Complex.re c.ofLp.1.property.2
  have h₃ : swap (ℝ × E) (frameTwo (D.metric p) e c) = frameTwo (D.metric p) e c := by
    ext m
    rw [swap_apply,frameTwo_apply,frameTwo_apply]
    have h₄ : (c.ofLp.1.val ![0,1]).re = (c.ofLp.1.val ![1,0]).re :=
      congrArg Complex.re (c.ofLp.1.property.1 0 1)
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h₄]
    ring
  rw [Jet.stf,h₁,h₃,zero_smul,sub_zero,← two_smul ℝ,smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]

end Screen

end Curvature.Optical.MassiveShear
