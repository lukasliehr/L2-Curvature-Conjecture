import Curvature.Einstein.Basic
import Curvature.Geometry.RicciCoordinates

/-!
# Gauge and source contractions on the full first-jet space

Definition 27.10 (`st:einstein-a:reduced-def`). The first slot of
the jet is the differentiation index. Polynomial formulas are evaluated
on arbitrary arrays first. Restricting to symmetric jets gives symmetry
of the two free indices for every choice of first derivatives.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein

open RicciCoordinates (G Q L D Jet Bidegree)

def jetArray (p : FirstJet) : Jet 4 := fun i => (p i).val

theorem jetArray_symm (p : FirstJet) (i : Fin 4) : (jetArray p i).IsSymm := symm (p i)

theorem det_ne_zero {z : Sym 4} (hz : z ∈ regular) : z.val.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (z.val.isUnit_iff_isUnit_det.mp hz)

def christoffel (z : Sym 4) (p : FirstJet) (k i j : Fin 4) : ℝ :=
  G z.val⁻¹ (jetArray p) k i j

theorem christoffel_symm (z : Sym 4) (p : FirstJet) (k i j : Fin 4) :
    christoffel z p k i j = christoffel z p k j i :=
  RicciCoordinates.G_symm (jetArray_symm p) _ _ _ _

theorem christoffel_lower {z : Sym 4} (hz : z ∈ regular) (p : FirstJet) (i j k : Fin 4) :
    (∑ l, z.val k l * christoffel z p l i j) =
      (1/2:ℝ) * ((p i).val j k + (p j).val i k - (p k).val i j) := by
  let H := jetArray p
  have he : z.val * z.val⁻¹ = 1 := (matrix_inverse_smooth _).2.2 z.val (det_ne_zero hz) |>.1
  calc
    _ = (1/2:ℝ) * ∑ r, (z.val * z.val⁻¹) k r * L H i j r := by
      simp only [christoffel,G,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun l _ => by unfold H; ring
    _ = _ := by
      rw [he]
      simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rfl

/-- The lower components after contraction, before imposing symmetry. -/
def gaugePolynomial (B : Mat 4) (H : Jet 4) (i : Fin 4) : ℝ :=
  ∑ a, ∑ b, B a b * (H a b i - (1/2:ℝ) * H i a b)

def gauge (z : Sym 4) (p : FirstJet) (i : Fin 4) : ℝ :=
  gaugePolynomial z.val⁻¹ (jetArray p) i

theorem gauge_formula (z : Sym 4) (p : FirstJet) (i : Fin 4) :
    gauge z p i = (∑ a, ∑ b, z.val⁻¹ a b * (p a).val b i) -
      (1/2:ℝ) * ∑ a, ∑ b, z.val⁻¹ a b * (p i).val a b := by
  simp only [gauge,gaugePolynomial,jetArray,mul_sub,mul_left_comm _ (1/2:ℝ),
    Finset.sum_sub_distrib,Finset.mul_sum]

theorem gauge_contraction {z : Sym 4} (hz : z ∈ regular) (p : FirstJet) (i : Fin 4) :
    gauge z p i = ∑ k, z.val i k * ∑ a, ∑ b, z.val⁻¹ a b * christoffel z p k a b := by
  have he : (∑ k, z.val i k * ∑ a, ∑ b, z.val⁻¹ a b * christoffel z p k a b) =
      ∑ a, ∑ b, z.val⁻¹ a b * ((1/2:ℝ) * ((p a).val b i + (p b).val a i - (p i).val a b)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← christoffel_lower hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hh : (∑ a, ∑ b, z.val⁻¹ a b * (p b).val a i) =
      ∑ a, ∑ b, z.val⁻¹ a b * (p a).val b i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by rw [(symm z).inv.apply]
  rw [gauge_formula,he]
  simp only [mul_left_comm _ (1/2:ℝ),mul_sub,mul_add,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hh]
  ring

theorem inverse_substitution (z : Sym 4) (p : FirstJet) (k i j : Fin 4) :
    D z.val⁻¹ (jetArray p) k i j = -(∑ a, ∑ b, z.val⁻¹ i a * z.val⁻¹ j b * (p k).val a b) := by
  rw [RicciCoordinates.D_apply,Finset.sum_comm]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [(symm z).inv.apply j b]
    unfold jetArray
    ring

def sourcePolynomial (B : Mat 4) (H : Jet 4) (i j : Fin 4) : ℝ :=
  2 * Q B H i j + 2 * ∑ k, G B H k i j * gaugePolynomial B H k

theorem sourcePolynomial_symm (B : Mat 4) (p : FirstJet) :
    (Matrix.of (sourcePolynomial B (jetArray p))).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.of_apply,sourcePolynomial,
    (RicciCoordinates.Q_symm (jetArray_symm p) B).apply i j,
    RicciCoordinates.G_symm (jetArray_symm p) B _ j i]

theorem gauge_degree (i : Fin 4) :
    Bidegree 1 1 (fun B H => gaugePolynomial B H i) :=
  .sum fun a => .sum fun b => .mul (.matrix a b) (.sub (.jet a b i) (.scale (1/2) (.jet i a b)))

theorem source_degree (i j : Fin 4) :
    Bidegree 2 2 (fun B H => sourcePolynomial B H i j) :=
  .add (.scale 2 (RicciCoordinates.Q_degree i j))
    (.scale 2 (.sum fun k => .mul (RicciCoordinates.G_degree k i j) (gauge_degree k)))

end Curvature.Einstein
