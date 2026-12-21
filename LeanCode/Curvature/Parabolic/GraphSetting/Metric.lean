import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Local graph coefficients in an ambient matrix jet

There is no exterior condition in these definitions. Positivity
of the ambient metric suffices for both inversions and for the
positive normalization of the graph conormal.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat Jet form form_apply form_symm)
open Sobolev (Domain axis sum_coord_axis)

def gamma (G : Mat 3) (p : Plane) : Mat 2 :=
  Matrix.of fun i j => form G (X p i) (X p j)

def W (G : Mat 3) (p : Plane) := √(form G⁻¹ (q p) (q p))

def N (G : Mat 3) (p : Plane) : Ambient :=
  (W G p)⁻¹ • euclideanOperator G⁻¹ (q p)

def connection (G : Mat 3) (D : Jet 3) (u v : Ambient) : Ambient :=
  WithLp.toLp 2 fun a => ∑ i, ∑ j, RicciCoordinates.G G⁻¹ D a i j * u i * v j

def C (G : Mat 3) (D : Jet 3) (p : Plane) : Mat 2 :=
  Matrix.of fun i j => ⟪q p,connection G D (X p i) (X p j)⟫

def trace (g h : Mat 2) : ℝ := ∑ i, ∑ j, g⁻¹ i j * h i j

def B (G : Mat 3) (D : Jet 3) (K : Mat 3) (p : Plane) : ℝ :=
  trace (gamma G p) (C G D p) + W G p * (1 + form K (N G p) (N G p))

theorem lift_sum (v p : Plane) : ∑ i, v i • X p i = lift p v := by
  simpa only [map_sum,map_smul,lift_axis] using congrArg (lift p) (sum_coord_axis v)

theorem gamma_form (G : Mat 3) (p u v : Plane) :
    form (gamma G p) u v = form G (lift p u) (lift p v) := by
  rw [form_apply,← lift_sum u]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [← lift_sum v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,
    gamma,Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gamma_symm {G : Mat 3} (h : G.IsSymm) (p : Plane) : (gamma G p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => form_symm h _ _

theorem form_positive {n : ℕ} {G : Mat n} (h : G.PosDef) {v : Domain n} (hv : v ≠ 0) :
    0 < form G v v := by
  rw [form_dot]
  simpa only [star_trivial] using h.dotProduct_mulVec_pos
    (show v.ofLp ≠ 0 from fun e => hv (PiLp.ext fun i => congrFun e i))

theorem gamma_positive {G : Mat 3} (h : G.PosDef) (p : Plane) : (gamma G p).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (gamma_symm (Matrix.isHermitian_iff_isSymm.mp h.isHermitian) p),?_⟩
  intro v hv
  let x : Plane := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun he => hv (congrArg (fun y : Plane => y.ofLp) he)
  rw [star_trivial]
  change 0 < x.ofLp ⬝ᵥ (gamma G p) *ᵥ x.ofLp
  rw [← form_dot,gamma_form]
  exact form_positive h (fun he => hx (lift_injective p (he.trans (map_zero _).symm)))

theorem W_pos {G : Mat 3} (h : G.PosDef) (p : Plane) : 0 < W G p :=
  Real.sqrt_pos.mpr (form_positive h.inv (q_ne p))

theorem W_sq {G : Mat 3} (h : G.PosDef) (p : Plane) :
    W G p ^ 2 = form G⁻¹ (q p) (q p) := Real.sq_sqrt (form_positive h.inv (q_ne p)).le

theorem connection_coordinates (g : Field) (x u v : Ambient) (a : Fin 3) :
    connection (g x) (RicciCoordinates.grad g x) u v a =
      ∑ i, ∑ j, RicciCoordinates.Γ g a i j x * u i * v j := rfl

end Curvature.Parabolic.Graph
