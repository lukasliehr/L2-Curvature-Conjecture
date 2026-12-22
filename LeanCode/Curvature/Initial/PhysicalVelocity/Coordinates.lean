import Curvature.Initial.PhysicalVelocity.Basic
import Curvature.Initial.PhysicalVelocity.Jet

/-!
# Chordal derivatives of the signed column

For `st:physical-metric:word-transfer:estimate`, extract any one
component from the Cartesian and round square sums before
applying the uniform chart rule. The same constant works for
the column and for every spatial partial of the column.
-/

open Filter MeasureTheory Set Manifold
open scoped Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (Frame frame Plane chart disk)
open Coercivity (size smallDisk disk_subset)
open Inversion (Seed Sign q)
open Parabolic.Graph (Field)
open Sobolev (axis)

variable {ν : Sphere} {B : ℝ} {F : Sphere → Space}

theorem size_component {ι : Type*} [Fintype ι] (f : Sphere → EuclideanSpace ℝ ι)
    (w : Sphere) (j : ℕ) (i : ι) :
    size (fun z => f z i) j w ≤ angular f w j :=
  Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k =>
    Coercivity.square (frame w) (Bounds.jets f j w k))
      (fun _ _ => Coercivity.square_nonneg ..) (Finset.mem_univ i))

theorem size_zero (f : Sphere → ℝ) (w : Sphere) : size f 0 w = |f w| := by
  rw [size,Coercivity.square,Fintype.sum_subsingleton _ Fin.elim0,Coercivity.jet_zero,
    Real.sqrt_sq_eq_abs]

def chartCost := Coercivity.coordinate_bounds.choose

theorem chartCost_one : 1 ≤ chartCost := Coercivity.coordinate_bounds.choose_spec.1

def vectorCost (A : ℝ) := 3 * (chartCost * (A+A))

theorem vectorCost_nonneg {A : ℝ} (ha : 0 ≤ A) : 0 ≤ vectorCost A := by
  have hc := zero_le_one.trans chartCost_one
  unfold vectorCost
  positivity

theorem scalar_jet {A : ℝ} (ha : 0 ≤ A) (b : Frame ν) {f : Sphere → ℝ}
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) (hf : ∀ w j, j ≤ 2 → size f j w ≤ A) :
    Jet (chartCost * (A+A)) (f ∘ chart b) := by
  have hc := zero_le_one.trans chartCost_one
  have h := Coercivity.coordinate_bounds.choose_spec.2 b f
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  refine ⟨contMDiffOn_iff_contDiffOn.mp (hs.comp_contMDiffOn (CapArea.chart_smooth b)),?_,?_,?_⟩
  · intro y _
    rw [Function.comp_apply,Real.norm_eq_abs,← size_zero]
    exact (hf _ 0 (by decide)).trans ((le_add_of_nonneg_right ha).trans
      (le_mul_of_one_le_left (by positivity) chartCost_one))
  · intro i y hy
    exact ((h y hy).1 i).trans (mul_le_mul_of_nonneg_left
      ((hf _ 1 (by decide)).trans (le_add_of_nonneg_right ha)) hc)
  intro i j y hy
  exact ((h y hy).2 i j).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hf _ 1 (by decide)) (hf _ 2 (by decide))) hc)

private theorem from_coord {v : Space} (hv : ∀ i, ‖v i‖ ≤ B) : ‖v‖ ≤ 3 * B := by
  apply le_trans (b := ∑ i, ‖v i‖)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)).trans_eq (by simp)

theorem vector_jet {A : ℝ} (ha : 0 ≤ A) (b : Frame ν)
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ F)
    (hf : ∀ i w j, j ≤ 2 → size (fun z => F z i) j w ≤ A) :
    Jet (vectorCost A) (F ∘ chart b) := by
  let L (i : I) := EuclideanSpace.proj (𝕜 := ℝ) (ι := I) i
  have hc : ContDiffOn ℝ ∞ (F ∘ chart b) disk :=
    contMDiffOn_iff_contDiffOn.mp (hs.comp_contMDiffOn (CapArea.chart_smooth b))
  have h (i : I) : Jet (chartCost * (A+A)) (L i ∘ (F ∘ chart b)) :=
    scalar_jet ha b ((L i).contDiff.contMDiff.comp hs) (hf i)
  refine ⟨hc,fun y hy => from_coord fun i => (h i).value y hy,?_,?_⟩
  · intro j y hy
    refine from_coord fun i => ?_
    have he := (h i).first j y hy
    rw [slot_comp hc (fun _ _ => (L i).contDiff.contDiffAt) j (disk_subset hy)] at he
    dsimp only at he
    rw [ContinuousLinearMap.fderiv] at he
    exact he
  intro j k y hy
  refine from_coord fun i => ?_
  have he := (h i).second j k y hy
  rw [slot_comp₂ hc (fun _ _ => (L i).contDiff.contDiffAt) j k (disk_subset hy)] at he
  have hL : fderiv ℝ (L i) = fun _ => L i := funext fun _ => ContinuousLinearMap.fderiv _
  simp [hL] at he
  exact he

variable {g h : Field} {u : Seed} {σ : Sign} {A : ℝ} {x : Space}

theorem Outer.pair_le (H : Outer A u σ) (hx : 3/4 ≤ ‖x‖) (w : Sphere) (j : ℕ) (hj : j ≤ 2) :
    angular (fun z => q u σ (x,z)) w j ≤ A ∧ angular (derivative u σ x) w j ≤ A := by
  have hn {ι : Type} [Fintype ι] (f : Sphere → EuclideanSpace ℝ ι) (k) :
      0 ≤ angular f w k := Real.sqrt_nonneg _
  have he := (Finset.single_le_sum (f := fun k => angular (fun z => q u σ (x,z)) w k +
    angular (derivative u σ x) w k) (fun _ _ => add_nonneg (hn ..) (hn ..))
      (Finset.mem_range.mpr (by omega : j < 3))).trans (H.derivatives x hx w)
  exact ⟨(le_add_of_nonneg_right (hn ..)).trans he,(le_add_of_nonneg_left (hn ..)).trans he⟩

theorem Outer.q_jet (H : Outer A u σ) (D : Input g h u) (ha : 0 ≤ A) (hx : 3/4 ≤ ‖x‖)
    (b : Frame ν) : Jet (vectorCost A) ((fun z => q u σ (x,z)) ∘ chart b) :=
  vector_jet ha b ((Inversion.q_smooth D.data σ).comp (contMDiff_const.prodMk contMDiff_id))
    (fun i w j hj => (size_component (fun z => q u σ (x,z)) w j i).trans (H.pair_le hx w j hj).1)

theorem Outer.dq_jet (H : Outer A u σ) (D : Input g h u) (ha : 0 ≤ A) (hx : 3/4 ≤ ‖x‖)
    (b : Frame ν) (i : I) :
    Jet (vectorCost A) ((fun z => dq u σ x z i) ∘ chart b) :=
  vector_jet ha b ((Differentiate.partial_smooth (Inversion.q_smooth D.data σ) i).comp
    (contMDiff_const.prodMk contMDiff_id))
    (fun k w j hj => (size_component (derivative u σ x) w j (i,k)).trans (H.pair_le hx w j hj).2)

end Curvature.Initial.PhysicalVelocity
