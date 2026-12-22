import Curvature.Geometry.Optical

/-!
# Differentiating the spacetime contraction on an open domain

Local version of the moving basis argument in
`DivCurl.Recovery.Sobolev.Pairing`. The curve need only remain in
the optical domain near its centre. No global extension is used.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Tensor
open Atlas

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

theorem act_metricPair_on (hg : SmoothMetric I g) (X : TangentField E M)
    {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    Curvature.act X (fun y => metricPair (hg.flat y) 0 d (F y) (G y)) x =
      metricPair (hg.flat x) 0 d (covAlong b hg X F x) (G x) +
      metricPair (hg.flat x) 0 d (F x) (covAlong b hg X G x) := by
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
  have hu := moving_derivative hg X ho hx (smooth_scalar b ho hs) e e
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

end Curvature.Tensor
