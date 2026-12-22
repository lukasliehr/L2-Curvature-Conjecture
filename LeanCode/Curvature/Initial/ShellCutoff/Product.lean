import Curvature.Initial.ShellRound.Basic

/-!
# Cartesian product rule with the full angular array

The multiplication acts on each component of the same Euclidean
array. Each derivative slot is assigned to one of the two factors,
giving the factor two at every order, including repeated slots.
-/

open Filter Metric Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ShellCutoff
open Parabolic.Graph (Ambient)
open Sobolev (directional axis)

set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

abbrev Word := List (Fin 3)

def partialWord (l : Word) (f : Ambient → ℝ) :=
  directional (l.map axis) f

theorem append (l k : Word) (f : Ambient → ℝ) :
    partialWord (l ++ k) f = partialWord l (partialWord k f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.cons_append]
    change (fun y => fderiv ℝ (partialWord (l ++ k) f) y (axis i)) = _
    rw [ih]
    rfl

variable {Ω : Set Ambient} {x : Ambient} {f g : Ambient → ℝ}

theorem smooth (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (l : Word) :
    ContDiffOn ℝ ∞ (partialWord l f) Ω := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem add (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (l : Word) : EqOn (partialWord l (fun y => f y + g y))
      (fun y => partialWord l f y + partialWord l g y) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro y hy
    change fderiv ℝ (partialWord l _) y (axis i) = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq,fderiv_fun_add
      (((smooth ho hf l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      (((smooth ho hg l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))]
    rfl

theorem product_step (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) (l : Word) (i : Fin 3) :
    partialWord (l ++ [i]) (fun y => f y * g y) x =
      partialWord l (fun y => f y * partialWord [i] g y) x +
      partialWord l (fun y => partialWord [i] f y * g y) x := by
  have he : EqOn (partialWord [i] (fun y => f y * g y))
      (fun y => f y * partialWord [i] g y + partialWord [i] f y * g y) Ω := by
    intro y hy
    change fderiv ℝ (fun y => f y * g y) y (axis i) = _
    rw [fderiv_fun_mul ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)),add_apply,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (g y)]
    rfl
  rw [append]
  refine Eq.trans ?_ (add ho (hf.mul (smooth ho hg [i])) ((smooth ho hf [i]).mul hg) l hx)
  exact (Sobolev.directional_congr (he.eventuallyEq_of_mem (ho.mem_nhds hx))
    (l.map axis)).eq_of_nhds

variable {ι : Type} [Fintype ι] {u : ι → Ambient → ℝ}

def array (l : Word) (u : ι → Ambient → ℝ) (x : Ambient) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a => partialWord l (u a) x

theorem product (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hu : ∀ a, ContDiffOn ℝ ∞ (u a) Ω)
    (hx : x ∈ Ω) (l : Word) {M : ℝ} (h : ∀ a b : Word, a.length + b.length = l.length →
      |partialWord a f x| * ‖array b u x‖ ≤ M) :
    ‖array l (fun i y => f y * u i y) x‖ ≤ 2^l.length * M := by
  induction l using List.reverseRecOn generalizing f u with
  | nil =>
    have he : array [] (fun i y => f y * u i y) x = f x • array [] u x :=
      PiLp.ext fun _ => rfl
    rw [he,norm_smul,Real.norm_eq_abs,List.length_nil,pow_zero,one_mul]
    exact h [] [] rfl
  | append_singleton l i ih =>
    have he : array (l ++ [i]) (fun j y => f y * u j y) x =
        array l (fun j y => f y * partialWord [i] (u j) y) x +
        array l (fun j y => partialWord [i] f y * u j y) x :=
      PiLp.ext fun j => product_step ho hf (hu j) hx l i
    have h₁ := ih hf (fun j => smooth ho (hu j) [i]) (fun a b hab => by
      have hb : array b (fun j => partialWord [i] (u j)) x = array (b ++ [i]) u x := by
        apply PiLp.ext
        intro j
        exact congrFun (append b [i] (u j)).symm x
      rw [hb]
      exact h _ _ (by simp [← hab,Nat.add_assoc]))
    have h₂ := ih (smooth ho hf [i]) hu (fun a b hab => by
      rw [← append]
      exact h _ _ (by simp; omega))
    rw [he,List.length_append,List.length_singleton,pow_succ]
    exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Curvature.Initial.ShellCutoff
