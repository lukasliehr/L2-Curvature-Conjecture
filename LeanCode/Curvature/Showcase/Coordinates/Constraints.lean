import Curvature.Showcase.Coordinates.Slice

/-!
# The constraint equations of the showcase

The divergence of the showcase contracts the direction of the derivative with the first slot of the
second form, the one of the library with the last slot. For a symmetric second form the covariant
derivative is symmetric in the last two slots, so both agree. Symmetry is needed: on the product of
a line and an open part of the unit sphere, `k = √2 dr ⊗ dϑ` has `tr k = 0`, `|k|² = 2 = R` and
divergence zero in the first slot, but not in the last.
-/

open Set Filter Module Manifold IsManifold
open scoped ContDiff Topology

noncomputable section

universe u

namespace Curvature.Showcase

/-- The covariant derivative of a symmetric two-tensor is symmetric in the last two slots. -/
theorem LocalMetric.nabla_symm {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (P : LocalMetric ι V) {T : V → (Fin 2 → ι) → ℝ}
    (hT : ∀ y i j, T y ![i, j] = T y ![j, i]) (x : V) (i j l : ι) :
    P.nabla T x ![i, j, l] = P.nabla T x ![i, l, j] := by
  have ht (a c : ι) : Fin.tail ![i, a, c] = ![a, c] := by
    funext s
    fin_cases s <;> rfl
  have h₀ (a c m : ι) : Function.update ![a, c] 0 m = ![m, c] := by
    funext s
    fin_cases s <;> rfl
  have h₁ (a c m : ι) : Function.update ![a, c] 1 m = ![a, m] := by
    funext s
    fin_cases s <;> rfl
  have he (a c : ι) : P.nabla T x ![i, a, c] = P.d i (fun y => T y ![a, c]) x -
      (∑ m, P.Γ m i a x * T x ![m, c] + ∑ m, P.Γ m i c x * T x ![a, m]) := by
    rw [nabla, Fin.sum_univ_two, ht]
    simp only [h₀, h₁]
    rfl
  rw [he, he, show (fun y => T y ![j, l]) = fun y => T y ![l, j] from funext fun y => hT y j l]
  simp only [hT x _ l, hT x j]
  rw [add_comm]

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
  (g : Metric S) (h : IsRiemannian 𝓘₃ g.inner) (k : Tensor2 S)

/-- The components of the divergence of a symmetric two-tensor. -/
theorem div_eq (hk : Atlas.SmoothEntries Initial.basis k) (hs : ∀ x v w, k x v w = k x w v) (x : S)
    (a : Fin 1 → Fin 3) :
    div g k x a = Initial.divergence h k x (Tensor.preferred Initial.basis x (a 0)) := by
  have hφ : chartAt E3 x ∈ maximalAtlas 𝓘₃ ∞ S := chart_mem_maximalAtlas x
  have hx : chartAt E3 x x ∈ (chartAt E3 x).target := mem_chart_target E3 x
  have H := inChart_expresses g hφ
  have hc (i j l : Fin 3) :
      (inChart (chartAt E3 x) g).nabla (compAt k x) (chartAt E3 x x) ![i, j, l] =
        Tensor.components (Tensor.preferred Initial.basis x) 0 3
          (Tensor.covariantDerivative Initial.basis h.toSmoothMetric (Tensor.ofFormField k) x)
          (Fin.elim0, ![i, j, l]) :=
    (nabla_inChart h hφ ((Tensor.regularOn_ofFormField_iff _).mpr hk) (compAt_inChart k x) hx
      ![i, j, l]).trans (Tensor.inChart_apply Initial.basis hφ (mem_chart_source E3 x) _ _ _)
  have hn (i j : Fin 3) : (Fin.cons i (Fin.cons j a) : Fin 3 → Fin 3) = ![i, j, a 0] := by
    funext s
    fin_cases s <;> rfl
  have hi (i j : Fin 3) : ((inChart (chartAt E3 x) g).g (chartAt E3 x x))⁻¹ i j =
      Initial.inverseGram h (Tensor.preferred Initial.basis x) j i := by
    rw [← inverse_center g h x, H.gram_eq ⟨hx, hx⟩]
    exact H.metric.inverse_gram_symm hx Initial.basis i j
  have hl : div g k x a = ∑ i, ∑ j, ((inChart (chartAt E3 x) g).g (chartAt E3 x x))⁻¹ i j *
      (inChart (chartAt E3 x) g).nabla (compAt k x) (chartAt E3 x x)
        (Fin.cons i (Fin.cons j a) : Fin 3 → Fin 3) := rfl
  rw [hl, Initial.divergence_components h k (Tensor.preferred Initial.basis x)]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hi, hn, LocalMetric.nabla_symm _ (fun y m l => hs _ _ _) _ _ _ _, hc]

/-- The constraint equations. The symmetry of `k` is part of the initial data. -/
theorem constraints_iff (hk : Atlas.SmoothEntries Initial.basis k)
    (hs : ∀ x v w, k x v w = k x w v) : Initial.Constraints h k ↔
      (∀ x, trace g k x = 0) ∧ (∀ x, scalar g x = tensorSq g k x 0) ∧ ∀ x, div g k x = 0 := by
  have hn (x : S) : tensorSq g k x 0 = Initial.normSq h k x :=
    tensorSq_eq g h k ((Tensor.regularOn_ofFormField_iff _).mpr hk).coarea x 0
  have hd (x : S) : div g k x = 0 ↔ Initial.divergence h k x = 0 := by
    constructor
    · intro H
      refine (Tensor.preferred Initial.basis x).ext fun i => ?_
      exact (div_eq g h k hk hs x fun _ => i).symm.trans (congrFun H _)
    · intro H
      funext a
      rw [div_eq g h k hk hs x a, H]
      rfl
  simp only [Initial.Constraints, trace_eq g h k, scalar_eq g h, hn, hd]
  exact ⟨fun H => ⟨fun x => (H x).1, fun x => (H x).2.2, fun x => (H x).2.1⟩,
    fun H x => ⟨H.1 x, H.2.2 x, H.2.1 x⟩⟩

end Curvature.Showcase
