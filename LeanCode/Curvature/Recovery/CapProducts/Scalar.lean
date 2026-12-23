import Curvature.Recovery.CapProducts.GraphNorms
import Curvature.Recovery.CapProducts.Orders
import Curvature.Recovery.CapWords.Finite

/-!
# Scalar data on any cap of the prefix

Proposition `st:a25-cap-data:scalar`. The sizes `D_j` are finite on every cap without quantitative
hypotheses. The induction over the orders gives the bounds of `n_i` and `d^(i+1) A₀` through the
order `m`, and with these bounds the graph terms of the words of length `m` are estimated.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open CapWords (geometricSize_lt_top)
open Connection (Setting)

/-- **Proposition** `st:a25-cap-data:scalar`. For `m ≥ 1` and `C₀, L, C_S, C_H ≥ 1` there is a
constant `c` depending only on these parameters. For every `Λ`, every datum of the cap setting with
`L, Λ, C_S, C_H` and every cap `s ∈ [0,S]` with `D₀(s) ≤ C₀ η` one has
`n_m + ∑_{|W|=m} (‖∇² d_W B‖₂ + ‖∇ T d_W B‖₂ + ‖d(d_W B)‖₂) ≤ c D_m` and
`‖d^(m+1) A₀‖₂ ≤ c η D_m` at `s`. -/
theorem scalar_data (m : ℕ) (hm : 1 ≤ m) (C₀ L CS CH : ℝ) (h₀ : 1 ≤ C₀) (hL : 1 ≤ L) (hS : 1 ≤ CS)
    (hH : 1 ≤ CH) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J,
      P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η) →
      P.slab.orderedSize B m s + graphSize P B m s ≤
          ENNReal.ofReal c * P.slab.geometricSize η m s ∧
        P.slab.leaves.slice 2 (jet C (m + 1) (timeArray C)) s ≤
          ENNReal.ofReal (c * η) * P.slab.geometricSize η m s := by
  obtain ⟨K,hK,hLK,horders⟩ := orders_through.{u,v,w} m C₀ L CS CH h₀ hL hS hH
  obtain ⟨c,hc,hgraph⟩ := graph_norms.{v,w,u} m hm K C₀ L CS hK h₀ hS hLK
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  refine ⟨K + c,hK.trans (le_add_of_nonneg_right hc₀),?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η h s hz
  have hf := geometricSize_lt_top h s m
  have hi := horders h s hf hz
  constructor
  · refine (add_le_add (hi m le_rfl).1 (hgraph h s hf hz hi)).trans_eq ?_
    rw [← add_mul,← ENNReal.ofReal_add hK₀ hc₀]
  · exact (hi m le_rfl).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₀) h.positive.le)) _)

end Curvature.Recovery.CapProducts
