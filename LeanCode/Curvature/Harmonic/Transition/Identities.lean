import Curvature.Harmonic.Transition.Estimates

/-!
# Differentiating the principal part of a transition equation

Step 3 of `st:fd019-2:atlas`. A derivative on the coefficient takes
away one derivative from the unknown. At order two the two terms with
one differentiated coefficient occur separately, even for equal indices.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Transition
open FixedChart (MetricField)
open RicciCoordinates (part coord_regular)

def u₁ (φ : Scalar) (w : ℕ → Scalar) (i : Fin 3) (n : ℕ) := φ * part i (w n)

def u₂ (φ : Scalar) (w : ℕ → Scalar) (i : Fin 3 × Fin 3) (n : ℕ) :=
  φ * part i.1 (part i.2 (w n))

variable {U : Set X} {x : X} {w : Scalar} {A : MetricField}

theorem smooth_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (part i f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

theorem commute_outer (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hx : x ∈ U)
    (i a b : Fin 3) :
    part i (part a (part b w)) x = part a (part b (part i w)) x := by
  let e := Sobolev.axis (d := 3)
  have he : [e i,e a,e b].Perm [e a,e b,e i] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ []).cons _)
  exact Sobolev.directional_perm (j := 3) ho (hw.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)) (by simp) he hx

private theorem product_sum {f g : Fin 3 → Fin 3 → Scalar}
    (hf : ∀ a b, DifferentiableAt ℝ (f a b) x)
    (hg : ∀ a b, DifferentiableAt ℝ (g a b) x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => ∑ a, ∑ b, f a b y * g a b y) x ∧
    part i (fun y => ∑ a, ∑ b, f a b y * g a b y) x =
      ∑ a, ∑ b, (part i (f a b) x * g a b x + f a b x * part i (g a b) x) := by
  have hd (a b) : DifferentiableAt ℝ (fun y => f a b y * g a b y) x := (hf a b).mul (hg a b)
  have hd' (a) : DifferentiableAt ℝ (fun y => ∑ b, f a b y * g a b y) x :=
    DifferentiableAt.fun_sum fun b _ => hd a b
  refine ⟨DifferentiableAt.fun_sum fun a _ => hd' a,?_⟩
  rw [part, fderiv_fun_sum (fun a _ => hd' a), sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_sum (fun b _ => hd a b), sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_fun_mul (hf a b) (hg a b), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, part, part]
  ring

theorem smooth_principal (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (ha : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (principal A w) U :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (coord_regular ha a b).mul (smooth_part ho (smooth_part ho hw b) a)

theorem principal_part (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (ha : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (i : Fin 3) :
    principal A (part i w) x = part i (principal A w) x -
      ∑ a, ∑ b, part i (fun y => A y a b) x * part a (part b w) x := by
  have h := (product_sum (f := fun a b y => A y a b) (g := fun a b => part a (part b w))
    (fun a b => ((coord_regular ha a b).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    (fun a b => ((smooth_part ho (smooth_part ho hw b) a).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)) i).2
  unfold principal
  simp only [h, commute_outer ho hw hx i, Finset.sum_add_distrib, add_sub_cancel_left]

theorem principal_part₂ (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (ha : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (i j : Fin 3) :
    principal A (part i (part j w)) x = part i (part j (principal A w)) x -
      ∑ a, ∑ b, (part i (part j (fun y => A y a b)) x * part a (part b w) x +
        part i (fun y => A y a b) x * part j (part a (part b w)) x +
        part j (fun y => A y a b) x * part i (part a (part b w)) x) := by
  let B (a b) := part j (fun y => A y a b)
  let D (a b) := part a (part b w)
  let R (y : X) := ∑ a, ∑ b, B a b y * D a b y
  have he : part j (principal A w) =ᶠ[𝓝 x] fun y => principal A (part j w) y + R y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (sub_eq_iff_eq_add.mp (principal_part ho hw ha hy j).symm)
  obtain ⟨hR,hR'⟩ := product_sum (f := B) (g := D)
    (fun a b => ((smooth_part ho (coord_regular ha a b) j).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp))
    (fun a b => ((smooth_part ho (smooth_part ho hw b) a).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)) i
  have hP := ((smooth_principal ho (smooth_part ho hw j) ha).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have he' : part i (part j (principal A w)) x =
      part i (principal A (part j w)) x + part i R x := by
    rw [part, he.fderiv_eq, fderiv_fun_add hP hR]
    rfl
  rw [principal_part ho (smooth_part ho hw j) ha hx,he']
  unfold R
  rw [hR']
  simp only [B,D,commute_outer ho hw hx j,Finset.sum_add_distrib]
  ring

end Curvature.Harmonic.Transition
