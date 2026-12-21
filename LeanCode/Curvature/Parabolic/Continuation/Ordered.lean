import Curvature.Parabolic.Continuation.Setting.Integer
import Curvature.Measure.Mollifier.Weak
import Curvature.DivCurl.Notation.Components

/-!
# Ordered derivatives of a plane vector field

Lemmas 21.2 and 21.8. The list always retains the order of the
coordinate derivatives. The first and second gradient norms are
unchanged when their indices are included in the whole list.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Ordered
open Graph (Plane)
open Sobolev (Gradient classicalGradient axis directional)

abbrev Word (j : ℕ) := Fin j → Fin 2
abbrev Target (j : ℕ) := PiLp 2 (fun _ : Word j => Plane)

def directions {j : ℕ} (a : Word j) : List Plane := (List.ofFn a).map axis

def D (j : ℕ) (f : Plane → Plane) (x : Plane) : Target j :=
  WithLp.toLp 2 fun a => directional (directions a) f x

def size (j : ℕ) (f : Plane → Plane) (x : Plane) : ℝ := ‖D j f x‖

variable {f : Plane → Plane}

theorem size_sq (j : ℕ) (f : Plane → Plane) (x : Plane) :
    ‖D j f x‖ ^ 2 = ∑ a : Word j, ‖directional (directions a) f x‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (D j f x)

theorem entry_le {j : ℕ} (a : Word j) (i : Fin 2) (f : Plane → Plane) (x : Plane) :
    |directional (directions a) f x i| ≤ size j f x :=
  (PiLp.norm_apply_le (directional (directions a) f x) i).trans (PiLp.norm_apply_le (D j f x) a)

theorem size_zero (f : Plane → Plane) (x : Plane) : size 0 f x = ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [size_sq,Fintype.sum_subsingleton _ Fin.elim0]
  simp [directions,directional]

theorem smooth (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (D j f) :=
  (contDiff_piLp 2).mpr fun a => Sobolev.directional_contDiff hf (directions a)

theorem gradient_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : Plane → V} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (classicalGradient u) :=
  (contDiff_piLp 2).mpr fun _ => (hu.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    contDiff_const

theorem cons {j : ℕ} (i : Fin 2) (a : Word j) :
    directions (Fin.cons i a : Word (j+1)) = axis i :: directions a := by
  simp [directions,List.ofFn_succ]

theorem project {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {u : Plane → V} (hu : ContDiff ℝ ∞ u) (x : Plane) (i : Fin 2) :
    L (classicalGradient u x i) = fderiv ℝ (fun y => L (u y)) x (axis i) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x
    (hu.differentiable (by simp) x).hasFDerivAt).fderiv.symm (axis i)

theorem first (hf : ContDiff ℝ ∞ f) {j : ℕ} (a : Word j) (i : Fin 2) (x : Plane) :
    classicalGradient (D j f) x i a = D (j+1) f x (Fin.cons i a) := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Word j => Plane) a
  change L (classicalGradient (D j f) x i) = directional (directions (Fin.cons i a)) f x
  rw [project L (smooth hf j),cons,directional]
  rfl

theorem next (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : Plane) :
    ‖classicalGradient (D j f) x‖ = size (j+1) f x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,size_sq,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => by rw [first hf]; rfl

theorem second (hf : ContDiff ℝ ∞ f) {j : ℕ} (a : Word j) (i k : Fin 2) (x : Plane) :
    classicalGradient (classicalGradient (D j f)) x i k a =
      D (j+2) f x (Fin.cons i (Fin.cons k a)) := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Word j => Plane) a).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => Target j) k)
  have he : (fun y => L (classicalGradient (D j f) y)) =
      (fun y => D (j+1) f y (Fin.cons k a)) := funext (first hf a k)
  change L (classicalGradient (classicalGradient (D j f)) x i) = _
  rw [project L (gradient_smooth (smooth hf j)),he,← first hf]
  exact (project (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Word (j+1) => Plane) (Fin.cons k a))
    (smooth hf (j+1)) x i).symm

theorem twice (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : Plane) :
    ‖classicalGradient (classicalGradient (D j f)) x‖ = size (j+2) f x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,size_sq,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sobolev.gradient_norm_sq,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => by rw [second hf]; rfl

end Curvature.Parabolic.Continuation.Ordered
