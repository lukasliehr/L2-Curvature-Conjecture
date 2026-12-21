import Curvature.Geometry.Optical.Bundle

/-!
# The inverse screen metric as an ambient tensor

Definition 10.57 (st:geometry:optical-def). Evaluating a covector in
one upper slot gives exactly its projected metric dual.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

def cometric : Field E M 2 0 := fun p =>
  hg.inverseTensorField p + Tensor.product (ofVector s.T p) (ofVector s.T p) -
    Tensor.product (ofVector s.N p) (ofVector s.N p)

private theorem repeated {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : V) (a b : Dual ℝ V) :
    evaluate ![a,b] Fin.elim0 (Tensor.product ((vectorEquiv V).symm x) ((vectorEquiv V).symm x)) =
      a x * b x := by
  rw [vectorEquiv_symm, product_elementary, evaluate_elementary]
  simp only [Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, mul_one]
  rw [Fin.prod_univ_two]
  rfl

theorem cometric_apply (hp : p ∈ U) (a b : Dual ℝ (TangentSpace I p)) :
    evaluate ![a,b] Fin.elim0 (s.cometric p) =
      a ((s.fibre p).proj ((hg.flat p).symm b)) := by
  rw [cometric, map_sub, map_add, ofVector_apply, ofVector_apply, repeated, repeated,
    SmoothMetric.inverseTensorField, inverseTensor_apply]
  exact ((s.validAt hp).cometric a b).symm

theorem smooth_cometric (b : Basis ι ℝ E) : RegularOn b ∞ s.cometric U := by
  have ht := (smoothOn_ofVector_iff b s.isOpen).mpr s.smoothT
  have hn := (smoothOn_ofVector_iff b s.isOpen).mpr s.smoothN
  have hi := regular_mono (hg.smooth_inverseTensorField b) (subset_univ U)
  intro c hc i j
  refine (((hi c hc i j).add (ht.product ht c hc i j)).sub (hn.product hn c hc i j)).congr ?_
  intro x _
  simp only [cometric, inChart, map_sub, map_add]

end Curvature.Optical.ScreenField
