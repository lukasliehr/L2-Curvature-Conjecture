import Curvature.Initial.Annulus.Auxiliary.Defects.Formulas
import Curvature.Initial.Annulus.Auxiliary.Defects.Extraction
import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic

/-!
# The momentum covector and its connection term

The free index in the divergence is a covariant slot. Its derivative
in the metric therefore subtracts the contraction of the momentum
with the Christoffel symbols, including on the support boundary.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field)
open Sobolev (axis)

variable {L : ℝ} (hL : 1 ≤ L)
include hL

theorem smooth_J (D : Sample L) : ContDiff ℝ ∞ (J D.g D.k) :=
  (contDiff_piLp 2).mpr fun j => (momentum hL j).smooth D

theorem entry_deriv (D : Sample L) (x : Ambient) (i j : Fin 3) :
    fderiv ℝ (J D.g D.k) x (axis i) j =
      fderiv ℝ (fun y => J D.g D.k y j) x (axis i) :=
  DFunLike.congr_fun ((EuclideanSpace.proj j : Ambient →L[ℝ] ℝ).hasFDerivAt.comp x
    ((smooth_J hL D).differentiable (by simp) x).hasFDerivAt).fderiv.symm (axis i)

theorem cov_entry (D : Sample L) (x : Ambient) (i j : Fin 3) :
    covJ D.g D.k x (axis i) (axis j) =
      fderiv ℝ (fun y => J D.g D.k y j) x (axis i) -
      ∑ a, J D.g D.k x a * symbol a i j D x := by
  let p := Geometric.patch D.h
  have he (a : Fin 3) : symbol a i j D x =
      Chart.christoffel (field D.g) x (axis i) (axis j) a :=
    (Annulus.gamma p a i j (mem_univ x)).trans
      (RicciCoordinates.Γ_chart p.metric₂ p.smooth_metric (mem_univ x) a i j)
  rw [covJ,← entry_deriv hL D x i j]
  congr 1
  · simp [axis,EuclideanSpace.inner_single_right]
  · rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact Finset.sum_congr rfl fun a _ => congrArg (J D.g D.k x a * ·) (he a).symm

theorem cov_component (i j : Fin 3) :
    Small (fun D : Sample L => fun x => covJ D.g D.k x (axis i) (axis j)) 0 := by
  simp_rw [cov_entry hL]
  exact ((momentum hL j).deriv i).sub (Bounds.sum fun a =>
    (momentum hL a).lower.mul (symbols hL a i j).lower.lower.limited)

theorem cov_global :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x i j, |covJ D.g D.k x (axis i) (axis j)| ≤ C * D.ε := by
  let u := fun (ij : Fin 3 × Fin 3) (D : Sample L) x =>
    covJ D.g D.k x (axis ij.1) (axis ij.2)
  have he (ij : Fin 3 × Fin 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D x, |u ij D x| ≤ C * D.ε := by
    refine global (cov_component hL ij.1 ij.2).value (fun D x hx => ?_)
    have hz := (zero_off D hx).2
    change covJ D.g D.k x (axis ij.1) (axis ij.2) = 0
    rw [covJ,hz.eq_of_nhds,hz.fderiv_eq]
    simp
  obtain ⟨C,hC,hc⟩ := finite_uniform he
  exact ⟨C,hC,fun D x i j => hc D x (i,j)⟩

theorem energy_global :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, ‖E D.g D.k x‖ ≤ C * D.ε ∧
      ∀ i, ‖fderiv ℝ (E D.g D.k) x (axis i)‖ ≤ C * D.ε :=
  first_global (energy hL) (fun D _ hx => (zero_off D hx).1)

theorem momentum_global :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Sample L) x, ‖J D.g D.k x‖ ≤ C * D.ε ∧
      ∀ i, ‖fderiv ℝ (J D.g D.k) x (axis i)‖ ≤ C * D.ε := by
  have hh (j : Fin 3) := first_global (momentum hL j) (fun D x hx =>
    (zero_off D hx).2.mono fun _ hy => congrArg (fun v : Ambient => v j) hy)
  choose C hC hc using hh
  let B := ∑ j, C j
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => hC _
  refine ⟨3*B,by positivity,fun D x => ?_⟩
  have hl (j) : C j * D.ε ≤ B * D.ε :=
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ => hC r)
      (Finset.mem_univ _)) D.pos
  rw [mul_assoc]
  refine ⟨norm_vector (mul_nonneg hb D.pos) fun j => (hc j D x).1.trans (hl j),fun i =>
    norm_vector (mul_nonneg hb D.pos) fun j => ?_⟩
  rw [entry_deriv hL]
  exact ((hc j D x).2 i).trans (hl j)

end Curvature.Initial.Annulus.Auxiliary.Defects
