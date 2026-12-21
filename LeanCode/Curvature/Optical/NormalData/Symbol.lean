import Curvature.Optical.NormalData.Basic

/-!
# Signed Hamiltonian and metric dual on the normal slab

For `st:fd031-1:normal-data` the real Euclidean dual identifies the
row of spatial partials with a column. The sign convention is
H = −σρ. Only the differentiations of H use nonzero momenta.
-/

open Filter Set
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

abbrev Event := ℝ × Space

def column (p : Space →L[ℝ] ℝ) : Space := (InnerProductSpace.toDual ℝ Space).symm p

theorem column_apply (p : Space →L[ℝ] ℝ) (v : Space) : ⟪column p,v⟫ = p v :=
  InnerProductSpace.toDual_symm_apply

theorem column_norm (p : Space →L[ℝ] ℝ) : ‖column p‖ = ‖p‖ :=
  (InnerProductSpace.toDual ℝ Space).symm.norm_map p

def momenta : Set Space := {p | p ≠ 0}

theorem momenta_open : IsOpen momenta := isClosed_singleton.isOpen_compl

variable {B : NormalBounds} (D : NormalData B) {t : ℝ}

def spacetime (z : Event) (u v : Event) :=
  -(D.n z)^2 * (u.1 * v.1) + bilinear (D.g z) u.2 v.2

def T (z : Event) : Event := ((D.n z)⁻¹,0)

def G (z : Event) := (D.g z)⁻¹

def Q (z : Event) := D.n z ^ 2 • D.G z

def rho (t : ℝ) (x p : Space) := √(bilinear (D.Q (t,x)) p p)

def H (σ : Sign) (t : ℝ) (x p : Space) := -σ.val * D.rho t x p

def Hx (σ : Sign) (t : ℝ) (x p : Space) :=
  _root_.gradient (fun y => D.H σ t y p) x

def Hp (σ : Sign) (t : ℝ) (x p : Space) :=
  _root_.gradient (fun q => D.H σ t x q) p

def raise (t : ℝ) (x p : Space) := op (D.G (t,x)) p

def length (t : ℝ) (x v : Space) := √(bilinear (D.g (t,x)) v v)

theorem n_pos (ht : t ∈ Icc 0 B.L) (x : Space) : 0 < D.n (t,x) :=
  B.lower_pos.trans_le (D.lapse t ht x).1

theorem g_pos (ht : t ∈ Icc 0 B.L) (x : Space) : (D.g (t,x)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (D.symmetric t ht x),?_⟩
  intro v hv
  let w : Space := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv (congrArg (fun y : Space => y.ofLp) h)
  have he := (mul_pos B.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le
    (D.metric t ht x w).1
  rw [bilinear_eq] at he
  rw [star_trivial]
  exact he

theorem T_future (ht : t ∈ Icc 0 B.L) (x : Space) : 0 < (D.T (t,x)).1 :=
  inv_pos.mpr (D.n_pos ht x)

theorem T_unit (ht : t ∈ Icc 0 B.L) (x : Space) :
    D.spacetime (t,x) (D.T (t,x)) (D.T (t,x)) = -1 := by
  have hn := (D.n_pos ht x).ne'
  simp only [spacetime,T,bilinear,map_zero,inner_zero_right,add_zero]
  field_simp

theorem T_normal (z : Event) (v : Space) : D.spacetime z (D.T z) (0,v) = 0 := by
  simp [spacetime,T,bilinear]

theorem lower_raise (ht : t ∈ Icc 0 B.L) (x p : Space) :
    op (D.g (t,x)) (D.raise t x p) = p := by
  unfold raise G op
  rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (D.g_pos ht x).det_pos.ne'),euclideanOperator_one]

theorem duality (ht : t ∈ Icc 0 B.L) (x : Space) (p : Space →L[ℝ] ℝ) (v : Space) :
    bilinear (D.g (t,x)) v (D.raise t x (column p)) = p v := by
  rw [bilinear,D.lower_raise ht,real_inner_comm,column_apply]

theorem length_eq (ht : t ∈ Icc 0 B.L) (x p : Space) :
    D.length t x (D.raise t x p) = √(bilinear (D.G (t,x)) p p) := by
  rw [length,bilinear,D.lower_raise ht,real_inner_comm]
  rfl

theorem rho_eq (ht : t ∈ Icc 0 B.L) (x p : Space) :
    D.rho t x p = D.n (t,x) * D.length t x (D.raise t x p) := by
  have hq : op (D.Q (t,x)) p = D.n (t,x)^2 • op (D.G (t,x)) p :=
    DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
      (D.n (t,x)^2) (D.G (t,x))) p
  rw [rho,D.length_eq ht,bilinear,hq,real_inner_smul_right,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (D.n_pos ht x).le]
  rfl

@[simp] theorem H_zero (σ : Sign) (t : ℝ) (x : Space) : D.H σ t x 0 = 0 := by
  simp [H,rho,bilinear]

theorem equation_pointwise (σ : Sign) (ht : t ∈ Icc 0 B.L) (x p : Space) (v : ℝ) :
    v = D.H σ t x p ↔
      (D.n (t,x))⁻¹ * v = -σ.val * D.length t x (D.raise t x p) := by
  rw [H,D.rho_eq ht,inv_mul_eq_iff_eq_mul₀ (D.n_pos ht x).ne',mul_left_comm]

end Curvature.Optical.NormalData
