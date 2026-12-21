import Curvature.Initial.ForcedStrip.VectorTrace.Time.Symbols

/-!
# Derivative of the normal connection matrix

The derivative in `st:initial-angular:vector-trace-prop` falls on
the Christoffel symbols or on the normal. Passing from the ordinary
to the covariant derivative of the normal costs one more symbol.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Time
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ form field)
open Continuity (frame length)
open Low (symbols symbolLength)
open Sobolev (sum_coord_axis axis classicalGradient)
open LapseMultipliers (scalar scalar_length scalar_deriv)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {x : Ambient}

include h

theorem normal_deriv (hx : x ∈ F.S w) (a i : Fin 3) :
    |fderivWithin ℝ (F.N g w) (F.S w) x (frame (g x) a) i| ≤
      2 * F.vectorDLength g w (F.N g w) x + 36 * symbolLength g x := by
  let e := frame (g x) a
  let N := F.N g w
  have he : fderivWithin ℝ N (F.S w) x e =
      F.vectorD g w N x e - Chart.christoffel (field g) x e (N x) :=
    (add_sub_cancel_right _ _).symm
  have hv : length (g x) (F.vectorD g w N x e) ≤ F.vectorDLength g w N x :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun r =>
      length (g x) (F.vectorD g w N x (frame (g x) r))^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))
  change |fderivWithin ℝ N (F.S w) x e i| ≤ _
  rw [he,PiLp.sub_apply]
  refine (abs_sub _ _).trans (add_le_add
    ((component h x _ _).trans (mul_le_mul_of_nonneg_left hv (by norm_num))) ?_)
  rw [on_axes]
  refine (sum_le (A := 2 * (6 * symbolLength g x)) fun j => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (normal_component h hx j) (gamma_axis h x e (frame_component h x a) i j)
    (abs_nonneg _) (by norm_num)

def majorant (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :=
  3 * ((2 * F.vectorDLength g w (F.N g w) x + 36 * symbolLength g x) * symbolLength g x +
    2 * (6 * ‖classicalGradient (symbols g) x‖))

theorem entry_deriv (hx : x ∈ F.S w) (i j a : Fin 3) :
    |fderivWithin ℝ (entry F g w i j) (F.S w) x (frame (g x) a)| ≤ majorant F g w x := by
  let e := frame (g x) a
  let N := F.N g w
  let n := fun (l : Fin 3) (z : Ambient) => N z l
  let L := fun l => (EuclideanSpace.proj (𝕜 := ℝ) l : Ambient →L[ℝ] ℝ)
  have he : entry F g w i j = fun z => ∑ l, n l z * Γ g i l j z :=
    funext fun z => gamma_first h z (N z) i j
  have hn : DifferentiableWithinAt ℝ N (F.S w) x :=
    ((h.inverse.joint_N h.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hv (l) := (L l).hasFDerivAt.comp_hasFDerivWithinAt x hn.hasFDerivWithinAt
  have hn' (l) : DifferentiableWithinAt ℝ (n l) (F.S w) x := (hv l).differentiableWithinAt
  have hg (l) : DifferentiableWithinAt ℝ (Γ g i l j) (F.S w) x := by
    let P : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj (i,l,j)
    exact (P.differentiable.comp ((symbols_smooth h).differentiable (by simp)) x).differentiableWithinAt
  have hu := F.unique w x hx
  rw [he,fderivWithin_fun_sum hu (A := fun l z => n l z * Γ g i l j z)
    (fun l _ => (hn' l).mul (hg l)),sum_apply]
  refine sum_le fun l => ?_
  have hd : fderivWithin ℝ (n l) (F.S w) x e = fderivWithin ℝ N (F.S w) x e l :=
    DFunLike.congr_fun ((hv l).fderivWithin hu) e
  rw [fderivWithin_fun_mul hu (hn' l) (hg l),add_apply,smul_apply,smul_apply,smul_eq_mul,
    smul_eq_mul]
  have h₁ := mul_le_mul (normal_deriv h hx a l) (gamma_le g x i l j) (abs_nonneg _)
    (by unfold Phase.vectorDLength symbolLength; positivity)
  have h₂ := mul_le_mul (normal_component h hx l) (gamma_deriv h hx i j l a)
    (abs_nonneg _) (by norm_num)
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,show frame (g x) a = e from rfl,hd]
  exact (add_le_add h₂ ((mul_comm _ _).trans_le h₁)).trans_eq (add_comm _ _)

theorem scalar_entry_deriv (hx : x ∈ F.S w) (i j : Fin 3) :
    F.tensorDLength g w (scalar ∘ entry F g w i j) x ≤ 3 * majorant F g w x := by
  have hn := (abs_nonneg _).trans (entry_deriv h hx i j 0)
  rw [Phase.tensorDLength,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp only [scalar_deriv (entry_regular h w i j) hx,scalar_length]
  refine le_trans (Finset.sum_le_sum (g := fun _ => majorant F g w x ^ 2)
    fun a _ => pow_le_pow_left₀ (abs_nonneg _) (entry_deriv h hx i j a) 2) ?_
  simp
  nlinarith [sq_nonneg (majorant F g w x)]

end Curvature.Initial.ForcedStrip.VectorTrace.Time
