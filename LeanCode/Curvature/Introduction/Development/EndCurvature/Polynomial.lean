import Curvature.Introduction.Development.EndCurvature.Analytic
import Curvature.Calculus.IntrinsicPolynomials
import Curvature.Harmonic.Exterior.Orders.Majorant

/-!
# Bounding the degree-two chart expressions

For `st:fd208-1:end-curvature`, a term of degree two either contains
one differentiated factor or two undifferentiated factors. Bound the
polynomials on a fixed inverse-matrix box before choosing the fields.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Development.EndCurvature

open Harmonic (X)
open Calculus.ProductDerivative (Index Field Component Expression Term Factor Data
  HasExpansion coefficient total total_cons)
open Calculus.IntrinsicPolynomials (length_le)
open Harmonic.ExteriorChart.Orders (Box coefficient_bound)
open Extension.Ball.Density (D₁ H_apply)
open RicciCoordinates (axis part entry_le part_coord)

local instance innerPolynomial : InnerProductSpace ℝ (RicciCoordinates.Mat 3) :=
  Harmonic.InteriorHessian.frobeniusInner 3

variable {O : Set X} {G K : Field} {x : X}

private theorem component_le (G K : Field) (x : X) (c : Component) :
    |c.value G K x| ≤ ‖D₁ G x‖ + ‖K x‖ := by
  cases c with
  | metric i a b =>
    exact ((entry_le (part i G x) a b).trans (PiLp.norm_apply_le (D₁ G x) i)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  | second a b => exact (entry_le (K x) a b).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem first_component_le (h : Data O G K) (hx : x ∈ O) (c : Component) (i : Index) :
    |part i (c.value G K) x| ≤ ‖D₁ (D₁ G) x‖ + ‖D₁ K x‖ := by
  cases c with
  | metric j a b =>
    have hd := h.metric.contDiffAt (h.openSet.mem_nhds hx)
    have hd' : DifferentiableAt ℝ (part j G) x :=
      ((hd.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    have hh := Harmonic.ExteriorChart.first_first (Ω := ⟨O,h.openSet⟩) h.metric hx
    change |part i (fun z => part j G z a b) x| ≤ _
    rw [part_coord hd', hh]
    have he : part i (part j G) x = Extension.Ball.Density.D₂ G x i j :=
      H_apply hd (axis i) (axis j)
    rw [he]
    exact ((entry_le _ a b).trans ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i))).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  | second a b =>
    change |part i (fun z => K z a b) x| ≤ _
    rw [part_coord ((h.second.contDiffAt (h.openSet.mem_nhds hx)).differentiableAt (by simp))]
    exact ((entry_le _ a b).trans (PiLp.norm_apply_le (D₁ K x) i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

private theorem product_le (h : Data O G K) (hx : x ∈ O) (l : List Factor)
    (hd : (l.map Factor.degree).sum = 2) :
    |(l.map fun a => a.value G K x).prod| ≤ cost (D₁ G) K x := by
  have hn := (length_le l).trans_eq hd
  rcases l with _ | ⟨⟨c,w⟩, _ | ⟨⟨d,z⟩,l⟩⟩
  · simp at hd
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Factor.degree] at hd
    rcases w with _ | ⟨i,w⟩
    · simp at hd
    · have he : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hd; omega)
      subst w
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact (first_component_le h hx c i).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have he : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
    subst l
    simp [Factor.degree] at hd
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    have hz : z = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    subst z
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, abs_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [sq]
    exact mul_le_mul (component_le G K x c) (component_le G K x d) (abs_nonneg _) (by positivity)

private theorem list_bound (l : List Term) (hd : ∀ m ∈ l, m.degree = 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {O G K x}, Data O G K → x ∈ O → Box G x (√3 * 2) →
      |total l G K x| ≤ B * cost (D₁ G) K x := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ _ _ => by simp [total]⟩
  | cons m l ih =>
    obtain ⟨b, hb, hb'⟩ := coefficient_bound m.coeff (by positivity : 0 ≤ √3 * 2)
    obtain ⟨c, hc, hc'⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    refine ⟨b + c, by positivity, ?_⟩
    intro O G K x h hx hi
    have he : |coefficient m.coeff G K x| ≤ b := hb' _ fun i => hi i.1 i.2
    rw [total_cons, Pi.add_apply, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ (hc' h hx hi))
    rw [Term.value, abs_mul]
    exact mul_le_mul he (product_le h hx m.factors (hd _ (by simp))) (abs_nonneg _) hb

theorem polynomial_bound {ι : Type} [Fintype ι] {u : ι → Expression}
    (hu : ∀ i, HasExpansion 2 1 (u i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {O G K x}, Data O G K → x ∈ O → Box G x (√3 * 2) →
      ∀ i, |u i G K x| ≤ B * cost (D₁ G) K x := by
  choose l hd he using hu
  choose b hb hb' using fun i => list_bound (l i) (fun m hm => (hd i m hm).1)
  refine ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb i, ?_⟩
  intro O G K x h hx hi i
  rw [he i h hx]
  exact (hb' i h hx hi).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)) (cost_nonneg _ _ _))

end Curvature.Development.EndCurvature
