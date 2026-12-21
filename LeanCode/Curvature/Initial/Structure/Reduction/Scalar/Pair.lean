import Curvature.Geometry.Optical.Smooth
import Curvature.DivCurl.Recovery.Sobolev.Pairing

/-!
# Differentiating a metric pairing on an open set

The moving frame proof of `Tensor.mvfderiv_metricPair` is local.
For `st:initial-angular:reductions` the two inputs need only be
regular on the original open domain of the level data. The
inverse metric is parallel along the same moving frame.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Reduction
open Atlas Tensor
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F G : Field E M 0 d} {b : Basis ι ℝ E}
local notation "I" => 𝓘(ℝ,E)

private theorem pair_expansion (hg : SmoothMetric I g) {x : M}
    (B : Basis ι ℝ (TangentSpace I x)) (A D : Tensor (TangentSpace I x) 0 d) :
    metricPair (hg.flat x) 0 d A D =
      ∑ i : Fin d → ι, ∑ j : Fin d → ι,
        components B 0 d A (Fin.elim0,i) * components B 0 d D (Fin.elim0,j) *
          ∏ a, components B 2 0 (hg.inverseTensorField x) (![i a,j a], Fin.elim0) := by
  have hh (i j : ι) :
      components B 2 0 (hg.inverseTensorField x) (![i,j],Fin.elim0) =
        (Matrix.of fun a b => hg.flat x (B a) (B b))⁻¹ i j := by
    rw [SmoothMetric.inverseTensorField,inverseTensor_components _ _ _ (hg.symm x)]
    rfl
  rw [metricPair_components B _ (hg.symm x)]
  simp only [Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul, hh]

theorem pairing_on (hg : SmoothMetric I g) {U : Set M} (ho : IsOpen U)
    (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    mvfderiv I (fun y => metricPair (hg.flat y) 0 d (F y) (G y)) x v =
      metricPair (hg.flat x) 0 d (covAt b hg F x v) (G x) +
      metricPair (hg.flat x) 0 d (F x) (covAt b hg G x v) := by
  let X : TangentField E M := fun _ => v
  let B := preferred b x
  let e : Fin 0 → ι := Fin.elim0
  let H := fun (i j : Fin d → ι) t =>
    ∏ a, movingEntries b g X x hg.inverseTensorField ![i a,j a] e t
  have hH (i j : Fin d → ι) : HasDerivAt (H i j) 0 0 := by
    have hh (a : Fin d) : HasDerivAt
        (movingEntries b g X x hg.inverseTensorField ![i a,j a] e) 0 0 := by
      have h := moving_derivative hg X isOpen_univ (mem_univ x)
        (hg.smooth_inverseTensorField b) ![i a,j a] e
      rw [covAlong_inverse, map_zero, Pi.zero_apply] at h
      exact h
    simpa only [smul_zero, Finset.sum_const_zero] using
      HasDerivAt.fun_finsetProd (u := Finset.univ) (fun a _ => hh a)
  have he (i j : Fin d → ι) :=
    ((moving_derivative hg X ho hx hF e i).mul
      (moving_derivative hg X ho hx hG e j)).mul (hH i j)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => he i j
  have hs := Optical.smooth_metricPair_on hg ho hF hG
  have hu := moving_derivative hg X ho hx
    (smooth_scalar b ho hs) e e
  rw [covAlong_scalar hg b X ho hx hs, scalar_component, scalar,
    LinearEquiv.apply_symm_apply] at hu
  refine (hu.unique (hd.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [moving_basis b g X ho hx] with t ht
    obtain ⟨q, _, C, _, hm⟩ := ht
    simp only [H, Pi.mul_apply, hm, scalar_component, scalar, LinearEquiv.apply_symm_apply]
    exact pair_expansion hg C _ _
  · rw [pair_expansion hg B, pair_expansion hg B]
    simp only [H, mul_zero, add_zero, moving_zero, add_mul, Finset.sum_add_distrib]
    rfl

end Curvature.Initial.LocalLevels.Reduction
