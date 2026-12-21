import Curvature.Initial.Local.Rotation.Basic

/-!
# The six hemisphere charts

Definition 44.4 (`st:initial-local:rotations`). The two remaining
components are ordered by the increasing map omitting the selected
index. The narrower domains of Definition 45.1(A2) have closure
in the corresponding open hemisphere.
-/

open Filter Metric Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.Local.Rotation
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)

abbrev Index := Fin 3 × Bool

def sign (c : Index) : ℝ := if c.2 then 1 else -1

theorem sign_sq (c : Index) : sign c ^ 2 = 1 := by unfold sign; split <;> norm_num

def patch (r : ℝ) (c : Index) : Set Sphere :=
  {w | r < sign c * w.val c.1}

theorem continuous_component (c : Index) : Continuous (fun w : Sphere => sign c * w.val c.1) :=
  continuous_const.mul ((EuclideanSpace.proj c.1).continuous.comp continuous_subtype_val)

theorem open_patch (r : ℝ) (c : Index) : IsOpen (patch r c) :=
  isOpen_lt continuous_const (continuous_component c)

theorem narrow (c : Index) : closure (patch (1/2) c) ⊆ patch 0 c := by
  refine (closure_minimal (t := {w : Sphere | 1/2 ≤ sign c * w.val c.1}) (fun w hw => le_of_lt (show 1/2 < sign c * w.val c.1 from hw))
    (isClosed_le continuous_const (continuous_component c))).trans ?_
  exact fun _ hw => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hw

theorem unit (w : Sphere) : ‖w.val‖ = 1 := by simp

theorem cover {r : ℝ} (hr : r ≤ 1/2) (w : Sphere) : ∃ c, w ∈ patch r c := by
  by_contra! h
  have hb (i : Fin 3) : w.val i ^ 2 ≤ 1/4 := by
    have hu := h (i,true)
    have hl := h (i,false)
    simp only [patch,mem_setOf_eq,sign,if_true,Bool.false_eq_true,if_false,not_lt,one_mul,
      neg_one_mul] at hu hl
    nlinarith
  have H := unit w
  have he := EuclideanSpace.real_norm_sq_eq w.val
  rw [H,Fin.sum_univ_three] at he
  linarith [hb 0,hb 1,hb 2]

def project (c : Index) (x : Ambient) : Plane :=
  WithLp.toLp 2 (fun i => x (c.1.succAbove i))

def inverse (c : Index) (y : Plane) : Ambient :=
  WithLp.toLp 2 (c.1.insertNth (α := fun _ => ℝ) (sign c * √(1 - ‖y‖^2)) y.ofLp)

@[simp] theorem project_apply (c : Index) (x : Ambient) (i : Fin 2) :
    project c x i = x (c.1.succAbove i) := rfl

@[simp] theorem inverse_apply (c : Index) (y : Plane) :
    inverse c y c.1 = sign c * √(1 - ‖y‖^2) := Fin.insertNth_apply_same (α := fun _ => ℝ) c.1 _ y.ofLp

@[simp] theorem inverse_other (c : Index) (y : Plane) (i : Fin 2) :
    inverse c y (c.1.succAbove i) = y i := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) c.1 (sign c * √(1 - ‖y‖^2)) y.ofLp i

@[simp] theorem right (c : Index) (y : Plane) : project c (inverse c y) = y :=
  PiLp.ext (inverse_other c y)

theorem norm_sq (c : Index) (x : Ambient) : ‖x‖^2 = (sign c * x c.1)^2 + ‖project c x‖^2 := by
  rw [mul_pow,sign_sq,one_mul,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succAbove _ c.1,
    EuclideanSpace.real_norm_sq_eq]
  rfl

theorem project_ball {c : Index} {w : Sphere} (hw : w ∈ patch 0 c) :
    project c w.val ∈ ball 0 1 := by
  have he := norm_sq c w.val
  rw [unit] at he
  rw [mem_ball_zero_iff]
  nlinarith [sq_pos_of_pos (show 0 < sign c * w.val c.1 from hw)]

theorem left {c : Index} {w : Sphere} (hw : w ∈ patch 0 c) :
    inverse c (project c w.val) = w.val := by
  apply PiLp.ext
  intro i
  refine Fin.succAboveCases c.1 ?_ (fun j => inverse_other c (project c w.val) j) i
  have he := norm_sq c w.val
  rw [unit] at he
  rw [inverse_apply,show 1 - ‖project c w.val‖^2 = (sign c * w.val c.1)^2 by linarith,
    Real.sqrt_sq (show 0 < sign c * w.val c.1 from hw).le,← mul_assoc,← sq,sign_sq,one_mul]

theorem radicand {y : Plane} (hy : y ∈ ball 0 1) : 0 < 1 - ‖y‖^2 := by
  rw [mem_ball_zero_iff] at hy
  nlinarith [norm_nonneg y]

theorem inverse_mem (c : Index) {y : Plane} (hy : y ∈ ball 0 1) :
    inverse c y ∈ Subtype.val '' patch 0 c := by
  have hn : ‖inverse c y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sq c,right,inverse_apply,← mul_assoc,← sq,sign_sq,one_mul,
      Real.sq_sqrt (radicand hy).le]
    ring
  refine ⟨⟨inverse c y,by simpa [mem_sphere] using hn⟩,?_,rfl⟩
  change 0 < sign c * inverse c y c.1
  rw [inverse_apply,← mul_assoc,← sq,sign_sq,one_mul]
  exact Real.sqrt_pos.mpr (radicand hy)

theorem project_smooth (c : Index) : ContDiff ℝ ∞ (project c) :=
  (contDiff_piLp 2).mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) (c.1.succAbove i)).contDiff

theorem inverse_smooth (c : Index) : ContDiffOn ℝ ∞ (inverse c) (ball 0 1) := by
  refine isOpen_ball.contDiffOn_iff.mpr fun y hy => (contDiffAt_piLp 2).mpr fun i => ?_
  refine Fin.succAboveCases c.1 ?_ (fun j => ?_) i
  · simp only [inverse_apply]
    exact contDiffAt_const.mul ((contDiffAt_const.sub
      (contDiffAt_id.norm_sq ℝ)).sqrt (radicand hy).ne')
  · simp only [inverse_other]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

theorem transition (c d : Index) :
    ContDiffOn ℝ ∞ (project d ∘ inverse c) (ball 0 1) :=
  (project_smooth d).comp_contDiffOn (inverse_smooth c)

end Curvature.Initial.Local.Rotation
