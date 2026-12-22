import Curvature.Optical.CutRows.Calculus

/-!
# Tangential derivatives of the null normals

At the fixed time the eikonal equality makes V unit throughout the
spatial patch. Only horizontal derivatives of this identity are used.
Symmetry of the spatial second form then gives the connection pairing
between L and B in `st:closure-frame:cut`.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.CutAmbient.Box

open Chart CutRows NormalFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Box E) {t : ℝ} {x : E}

local notation "Z" => ℝ × E

def second (M : Z → Z) (z : Z) : Form Z := (Q.g z).comp (D Q.g M z)

def torsion (z : Z) : Lin Z ℝ :=
  -(Q.g z (D Q.g Q.T z (space (Q.V z))))

def logD (z : Z) := fderiv ℝ (Real.log ∘ Q.b) z

omit [FiniteDimensional ℝ E] in
theorem second_apply (M : Z → Z) (z u w : Z) : Q.second M z u w = Q.g z (D Q.g M z u) w := rfl
omit [FiniteDimensional ℝ E] in
theorem torsion_apply (z u : Z) : Q.torsion z u = -Q.g z (D Q.g Q.T z (space (Q.V z))) u := rfl

theorem second_smooth {M : (ℝ × E) → (ℝ × E)} (hM : ContDiffOn ℝ ∞ M Q.W) :
    ContDiffOn ℝ ∞ (Q.second M) Q.W := by
  letI := FiniteDimensional.complete ℝ E
  exact Q.block.ambient.smooth.clm_comp (D_smooth Q.block.ambient hM)

theorem torsion_smooth : ContDiffOn ℝ ∞ Q.torsion Q.W := by
  letI := FiniteDimensional.complete ℝ E
  exact (Q.block.ambient.smooth.clm_apply ((D_smooth Q.block.ambient Q.T_smooth).clm_apply
    ((spaceL E).contDiff.comp_contDiffOn Q.V_smooth))).neg

omit [FiniteDimensional ℝ E] in
theorem logD_smooth : ContDiffOn ℝ ∞ Q.logD Q.W :=
  Q.log_smooth.fderiv_of_isOpen Q.isOpen (by simp)

def UnitAt (t : ℝ) : Prop := ∀ y ∈ Q.Y, Q.h (t,y) (Q.V (t,y)) (Q.V (t,y)) = 1

omit [FiniteDimensional ℝ E] in
theorem time_unit {z : Z} (hz : z ∈ Q.W) : Q.g z (Q.T z) (Q.T z) = -1 := by
  rw [Q.T_eq,Q.block.normal_unit hz]

omit [FiniteDimensional ℝ E] in
theorem time_space {z : Z} (hz : z ∈ Q.W) (u : E) : Q.g z (Q.T z) (space u) = 0 := by
  rw [Q.T_eq,Q.block.orthogonal hz]

omit [FiniteDimensional ℝ E] in
theorem L_time {z : Z} (hz : z ∈ Q.W) : Q.g z (Q.L z) (Q.T z) = -1 := by
  rw [Q.block.ambient.symm _ hz,Q.L_eq,map_add,Q.time_unit hz,Q.time_space hz,add_zero]

omit [FiniteDimensional ℝ E] in
theorem null_pairs (h : Q.UnitAt t) (hz : (t,x) ∈ Q.W) :
    Q.g (t,x) (Q.L (t,x)) (Q.L (t,x)) = 0 ∧ Q.g (t,x) (Q.B (t,x)) (Q.B (t,x)) = 0 ∧
      Q.g (t,x) (Q.L (t,x)) (Q.B (t,x)) = -2 := by
  have he (v : E) : Q.g (t,x) (space v) (Q.T (t,x)) = 0 :=
    (Q.block.ambient.symm _ hz _ _).trans (Q.time_space hz v)
  simp only [Q.L_eq,Q.B_eq,map_add,map_sub,add_apply,sub_apply,Q.time_unit hz,
    Q.time_space hz,he,Q.block.space_space hz,h _ hz.2]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem torsion_horizontal {z : Z} (hz : z ∈ Q.W) (u : E) :
    Q.g z (D Q.g Q.T z (space u)) (space (Q.V z)) = -Q.torsion z (space u) := by
  have h := Q.block.k_symm hz u (Q.V z)
  rw [k_apply,k_apply] at h
  have ht : Q.T = NormalFoliation.normal Q.n := funext Q.T_eq
  rw [torsion_apply,neg_neg,ht]
  exact neg_injective h

omit [FiniteDimensional ℝ E] in
theorem constant_pair_derivative (hz : (t,x) ∈ Q.W) {M N : (ℝ × E) → (ℝ × E)}
    (hM : ContDiffOn ℝ ∞ M Q.W) (hN : ContDiffOn ℝ ∞ N Q.W)
    {r : ℝ} (he : ∀ y ∈ Q.Y, Q.g (t,y) (M (t,y)) (N (t,y)) = r) (u : E) :
    Q.g (t,x) (D Q.g M (t,x) (space u)) (N (t,x)) +
      Q.g (t,x) (D Q.g N (t,x) (space u)) (M (t,x)) = 0 := by
  let F (z : Z) := Q.g z (M z) (N z)
  have hd : DifferentiableAt ℝ F (t,x) :=
    (((Q.block.ambient.smooth.clm_apply hM).clm_apply hN).contDiffAt
      (Q.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h : slice F t =ᶠ[𝓝 x] fun _ => r := (Q.open_space.eventually_mem hz.2).mono he
  have h' := h.fderiv_eq (𝕜 := ℝ)
  rw [slice_derivative hd,fderiv_const_apply] at h'
  rw [Q.block.ambient.symm _ hz (D Q.g N (t,x) (space u)),
    ← pair_deriv Q.block.ambient hz hM hN]
  exact DFunLike.congr_fun h' u

theorem normal_rows (h : Q.UnitAt t) (hz : (t,x) ∈ Q.W) (u : E) :
    let z := (t,x)
    Q.second Q.L z (space u) (Q.L z) = 0 ∧ Q.second Q.B z (space u) (Q.B z) = 0 ∧
      Q.second Q.L z (space u) (Q.B z) = 2 * Q.torsion z (space u) ∧
      Q.second Q.B z (space u) (Q.L z) = -2 * Q.torsion z (space u) := by
  have h₁ := Q.constant_pair_derivative hz Q.L_smooth Q.L_smooth
    (fun y hy => (Q.null_pairs (x := y) h ⟨hz.1,hy⟩).1) u
  have h₂ := Q.constant_pair_derivative hz Q.B_smooth Q.B_smooth
    (fun y hy => (Q.null_pairs (x := y) h ⟨hz.1,hy⟩).2.1) u
  have h₃ := Q.constant_pair_derivative hz Q.L_smooth Q.B_smooth
    (fun y hy => (Q.null_pairs (x := y) h ⟨hz.1,hy⟩).2.2) u
  have h₄ := Q.constant_pair_derivative hz Q.L_smooth Q.T_smooth
    (fun y hy => Q.L_time (z := (t,y)) ⟨hz.1,hy⟩) u
  have h₅ := Q.constant_pair_derivative hz Q.T_smooth Q.T_smooth
    (fun y hy => Q.time_unit (z := (t,y)) ⟨hz.1,hy⟩) u
  have h₆ := Q.torsion_horizontal hz u
  dsimp only [second_apply]
  simp only [Q.L_eq,Q.B_eq,map_add,map_sub] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₂]
  constructor <;> linarith only [h₁,h₃,h₄,h₅,h₆]

end Curvature.Optical.CutAmbient.Box
