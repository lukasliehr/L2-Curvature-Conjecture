import Curvature.Geometry.LapseEquation.Leaf
import Curvature.Geometry.OpticalNormalization

/-!
# The negative time convention on a normal product

Definition 73.2 (`st:fm098-1:normal-optical-data`). The time interval
is the open, order-connected set in `NormalFoliation.Data`. Vacuum
and maximality hold on the product. The phase may be specified on a
smaller open set, with no eikonal or regularity hypotheses off it.

Negating U gives the optical phase of Definition 10.57. Its screen,
projector, projected extensions and full spacetime-direction derivative
are used unchanged.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

/-- Normal optical data with TU negative. The time orientation is
`a.orientation`, for which `a.future` makes T future directed. -/
structure Negative (a : Data (E := E) I M) (O : Set (I × M)) where
  dimension : finrank ℝ E = 3
  vacuum : a.smooth.Vacuum
  maximal : ∀ p, a.H p = 0
  isOpen : IsOpen O
  U : I × M → ℝ
  smooth : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ U O
  null : ∀ p ∈ O, a.metric p (gradient A a.metric U p) (gradient A a.metric U p) = 0
  negative : ∀ p ∈ O, act a.T U p < 0

namespace Negative

variable {a : Data (E := E) I M} {O : Set (I × M)} (f : Negative a O)
    {p : I × M}

include f in
theorem dimension_four : finrank ℝ (ℝ × E) = 4 := by
  rw [finrank_prod, finrank_self, f.dimension]

theorem neg_time (p : I × M) : act a.T (-f.U) p = -act a.T f.U p := by
  rw [act, mvfderiv_neg, neg_apply, act]

theorem neg_gradient (p : I × M) :
    gradient A a.metric (-f.U) p = -gradient A a.metric f.U p := by
  rw [gradient, mvfderiv_neg, map_neg]
  rfl

theorem regular (hp : p ∈ O) : mvfderiv A f.U p ≠ 0 := by
  intro h
  have hn := f.negative p hp
  rw [act, h, zero_apply] at hn
  exact lt_irrefl _ hn

/-- The positive-time phase with the same level sets and reversed labels. -/
def phase : Phase a O where
  dimension := by rw [f.dimension_four]; decide
  isOpen := f.isOpen
  u := -f.U
  smooth := f.smooth.neg
  null p hp := by
    rw [a.smooth.gradient_pairing, f.neg_gradient, mvfderiv_neg, neg_apply, map_neg, neg_neg,
      ← a.smooth.gradient_pairing, f.null p hp]
  regular _ hp := by rw [mvfderiv_neg]; exact neg_ne_zero.mpr (f.regular hp)
  positive p hp := by rw [f.neg_time]; exact neg_pos.mpr (f.negative p hp)

abbrev b := f.phase.b
abbrev V := f.phase.N
abbrev L := f.phase.L
abbrev B := f.phase.Lbar
abbrev screen := f.phase.screen
abbrev chi := f.phase.chi
abbrev tau := f.phase.tau

/-- The spatial gradient of U as a vector in the tangent space of its slice. -/
def gradU (p : I × M) : TangentSpace S p.2 :=
  gradient S (a.h p.1) (fun x => f.U (p.1,x)) p.2

theorem b_eq (p : I × M) : f.b p = -(act a.T f.U p)⁻¹ := by
  change (act a.T (-f.U) p)⁻¹ = _
  rw [f.neg_time, inv_neg]

theorem time_eq (hp : p ∈ O) : -act a.T f.U p = (f.b p)⁻¹ :=
  (f.neg_time p).symm.trans (f.phase.length hp).2

theorem spatial_gradient (hp : p ∈ O) :
    f.phase.spatialGradient p = (0,-f.gradU p) := by
  rw [f.phase.spatialGradient_leaf hp]
  change ((0:ℝ), gradient S (a.h p.1) (-(fun x => f.U (p.1,x))) p.2) = _
  rw [gradient, mvfderiv_neg, map_neg]
  rfl

theorem length (hp : p ∈ O) :
    Real.sqrt (a.h p.1 p.2 (f.gradU p) (f.gradU p)) = -act a.T f.U p := by
  have h := (f.phase.length hp).1.trans (f.neg_time p)
  rw [f.spatial_gradient hp, a.metric_apply] at h
  simpa only [mul_zero, zero_add, map_neg, neg_apply, neg_neg] using h

theorem length_pos (hp : p ∈ O) :
    0 < Real.sqrt (a.h p.1 p.2 (f.gradU p) (f.gradU p)) :=
  (f.length hp).symm ▸ neg_pos.mpr (f.negative p hp)

theorem V_eq (hp : p ∈ O) : f.V p = (0,f.b p • f.gradU p) := by
  change (-f.b p) • f.phase.spatialGradient p = _
  rw [f.spatial_gradient hp]
  refine Prod.ext (smul_zero _) ?_
  change -f.b p • -f.gradU p = _
  rw [neg_smul, smul_neg, neg_neg]

theorem V_unit (hp : p ∈ O) :
    a.h p.1 p.2 (f.V p : ℝ × E).2 (f.V p : ℝ × E).2 = 1 := by
  have h := f.phase.unit hp
  rw [a.metric_apply] at h
  simpa only [f.phase.horizontal_N, mul_zero, zero_add] using h

theorem gradient_eq (hp : p ∈ O) :
    gradient A a.metric f.U p = (f.b p)⁻¹ • f.L p := by
  have h := f.phase.grad_generator hp
  change gradient A a.metric (-f.U) p = _ at h
  rw [f.neg_gradient, neg_smul] at h
  exact neg_injective h

theorem dU (hp : p ∈ O) (x : TangentSpace A p) :
    mvfderiv A f.U p x = (f.b p)⁻¹ * a.metric p (f.L p) x := by
  rw [← a.smooth.gradient_pairing, f.gradient_eq hp, map_smul,
    smul_apply, smul_eq_mul]

theorem pairing_T (x : TangentSpace A p) :
    a.metric p x (a.T p) = -a.lapseValue p * mvfderiv A (fun q : I × M => q.1.val) p x := by
  rw [Phase.clock_derivative, a.metric_symm]
  let w : TangentSpace S p.2 := (x : ℝ × E).2
  let y : TangentSpace A p := (0,w)
  have hx : x = (x : ℝ × E).1 • Data.timeField E p + y :=
    NormalFoliation.split (x : ℝ × E)
  have ho := a.orthogonal p.1 p.2 w
  rw [leaf_deriv] at ho
  change a.metric p (a.T p) y = 0 at ho
  nth_rw 1 [hx]
  rw [map_add, map_smul, smul_eq_mul, a.normal_time, ho, add_zero, mul_comm]

theorem pairing_V (hp : p ∈ O) (x : TangentSpace A p) (hx : (x : ℝ × E).1 = 0) :
    a.metric p x (f.V p) = f.b p * mvfderiv A f.U p x := by
  rw [f.dU hp x, ← mul_assoc, mul_inv_cancel₀ (f.phase.positive_b hp).ne', one_mul]
  change _ = a.metric p (a.T p + f.V p) x
  rw [map_add, add_apply, (Phase.horizontal_iff a p x).mpr hx,
    zero_add, a.metric_symm]

theorem screen_iff (hp : p ∈ O) (x : TangentSpace A p) :
    x ∈ (f.screen.fibre p).plane ↔
      mvfderiv A (fun q : I × M => q.1.val) p x = 0 ∧ mvfderiv A f.U p x = 0 := by
  rw [f.phase.screen_iff hp]
  change _ ∧ mvfderiv A (-f.U) p x = 0 ↔ _
  rw [mvfderiv_neg, neg_apply, neg_eq_zero]

theorem screen_rank (hp : p ∈ O) : finrank ℝ (f.screen.fibre p).plane = 2 := by
  rw [f.phase.screen_dim hp, f.dimension_four]

theorem gamma_eq (x y : (f.screen.fibre p).plane) :
    (f.screen.fibre p).gamma x y = a.h p.1 p.2 (x.val : ℝ × E).2 (y.val : ℝ × E).2 := by
  change a.metric p x.val y.val = _
  rw [a.metric_apply, (Phase.horizontal_iff a p x.val).mp x.property.1,
    mul_zero, zero_mul, zero_add]

theorem project_eq (hp : p ∈ O) (x : TangentSpace A p) :
    (f.screen.fibre p).proj x =
      x + a.metric p x (a.T p) • a.T p - a.metric p x (f.V p) • f.V p :=
  (f.screen.validAt hp).proj_formula x

theorem section_eq (t : I) (c : ℝ) :
    f.phase.sectionAt t (-c) = {q ∈ O | q.1 = t ∧ f.U q = c} := by
  ext q
  exact and_congr_right fun _ => and_congr_right fun _ => neg_inj

end Negative
end Curvature.Optical
