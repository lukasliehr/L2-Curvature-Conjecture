import Curvature.Tensor.Derivative.Scalar

/-!
# Metric compatibility in all slots

The metric has derivative zero in the first-order parallel frame. In this
frame the entire coefficient matrix used in a lowering operation has zero
derivative. The raising identity follows by applying the inverse map.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

theorem smooth_metric (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E) :
    RegularOn b ∞ (ofFormField g) univ :=
  (regularOn_ofFormField_iff b).mpr fun _ hχ =>
    (smooth_entries_iff b).mpr (hg.chart_metric hχ).smooth

theorem covarAt_metric (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) {x : E} (hx : x ∈ χ.target) (v : E)
    (I : Fin 0 → ι) (J : Fin 2 → ι) :
    covarAt b g χ (ofFormField g) x v I J = 0 := by
  let G := coefficients χ g
  let A := christoffel G x v
  have H := hg.chart_metric hχ
  have hd := ((H.smooth.contDiffAt (H.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have he (K : Fin 2 → ι) : inChart b χ (ofFormField g) I K =ᶠ[𝓝 x]
      fun z => G z (b (K 0)) (b (K 1)) :=
    (χ.open_target.eventually_mem hx).mono fun _ hz => inChart_ofFormField b hχ g I K hz
  have df : fderiv ℝ (inChart b χ (ofFormField g) I J) x v =
      G x (A (b (J 0))) (b (J 1)) + G x (b (J 0)) (A (b (J 1))) := by
    rw [(he J).fderiv_eq, (hasFDerivAt_eval (hasFDerivAt_eval hd _ ) _).fderiv]
    exact H.compatible hx _ _ _
  rw [covarAt_apply, df, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero,
    Fin.sum_univ_two]
  simp only [inChart_ofFormField b hχ g _ _ hx, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Module.Basis.dualBasis_apply]
  apply sub_eq_zero.mpr
  congr 1
  · conv_lhs => rw [← b.sum_repr (A (b (J 0)))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, A, G]
  · conv_lhs => rw [← b.sum_repr (A (b (J 1)))]
    simp only [map_sum, map_smul, smul_eq_mul, A, G]

theorem covAt_metric (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E)
    (p : M) (v : TangentSpace I₀ p) : covAt b hg (ofFormField g) p v = 0 := by
  apply (components (preferred b p) 0 2).injective
  funext ij
  rw [covAt, LinearEquiv.apply_symm_apply, map_zero]
  exact covarAt_metric hg b (chart_mem_maximalAtlas p)
    ((chartAt E p).map_source (mem_chart_source E p)) _ _ _

theorem covariantDerivative_metric (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E) :
    covariantDerivative b hg (ofFormField g) = 0 := by
  funext p
  apply ext_insert (preferred b p)
  intro v
  rw [covariantDerivative_insert, covAt_metric, Pi.zero_apply, map_zero]

theorem metric_components (B : Basis ι ℝ (TangentSpace I₀ p)) (g : BilinearField I₀ M)
    (i j : ι) :
    components B 0 2 (ofFormField g p) (Fin.elim0, ![i, j]) = g p (B i) (B j) := by
  letI := tangent_finite I₀ p
  rw [components_eq_evaluate, ofFormField, ofBilinear_apply]
  rfl

theorem covAlong_lowerSlot (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {F : Field E M (r + 1) s} (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (i : Fin (r + 1)) (j : Fin (s + 1)) :
    covAlong b hg X (hg.lowerSlot i j F) p = lower (hg.flat p) i j (covAlong b hg X F p) := by
  apply (components (preferred b p) _ _).injective
  funext ij
  obtain ⟨I, K⟩ := ij
  obtain ⟨⟨k, J⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ => ι) j).surjective K
  let G (a : ι) := movingEntries b g X p (ofFormField g) Fin.elim0 ![k,a]
  have hG (a : ι) : HasDerivAt (G a) 0 0 := by
    have d := moving_derivative hg X isOpen_univ (mem_univ p) (smooth_metric hg b) Fin.elim0 ![k,a]
    rw [covAlong, covAt_metric, map_zero, Pi.zero_apply] at d
    exact d
  let A (a : ι) := i.insertNth (α := fun _ => ι) a I
  have h (a : ι) : HasDerivAt (G a * movingEntries b g X p F (A a) J)
      (hg.flat p (preferred b p k) (preferred b p a) *
        components (preferred b p) _ _ (covAlong b hg X F p) (A a, J)) 0 := by
    have d := (hG a).mul (moving_derivative hg X hU hu hF (A a) J)
    simp only [zero_mul, zero_add, G, moving_zero, metric_components] at d
    exact d
  change _ = components _ _ _ _ (I, j.insertNth (α := fun _ => ι) k J)
  rw [lower_components _ _ (hg.symm p)]
  refine (moving_derivative hg X hU hu (hg.smooth_lowerSlot b i j hF) I
    (j.insertNth (α := fun _ => ι) k J)).unique
      ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ => h a).congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X hU hu] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  simp only [Pi.mul_apply, G, he, metric_components]
  exact lower_components B (hg.flat q) (hg.symm q) i j (F q) I J k

theorem covAlong_raiseSlot (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {F : Field E M r (s + 1)} (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (i : Fin (r + 1)) (j : Fin (s + 1)) :
    covAlong b hg X ((hg.lowerSlot i j).symm F) p =
      (lower (hg.flat p) i j).symm (covAlong b hg X F p) := by
  have h := covAlong_lowerSlot hg X hU hu (hg.smooth_raiseSlot b i j hF) i j
  rw [LinearEquiv.apply_symm_apply] at h
  exact (LinearEquiv.eq_symm_apply _).mpr h.symm

end Curvature.Tensor
