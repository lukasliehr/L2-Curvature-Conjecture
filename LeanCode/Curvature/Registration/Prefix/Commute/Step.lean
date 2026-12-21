import Curvature.Registration.Prefix.Commute.Curvature
import Curvature.Registration.Prefix.Commute.Exchange

/-!
# Tracing the third derivative and propagating its identity

For `jet:commute`, only the paired derivative changes position. The
first interchange has a one-letter prefix, so its ordered Leibniz sum
has exactly two terms.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)


open WeylArray (metricB metricM metricP metricSymP)

omit [FiniteDimensional ℝ E] in
theorem trace_rule (G : Metric) (l : Word) (hl : 4 ≤ l.length) :
    LinearRule E (fun X => trace G X l) := by
  intro x v Y D h
  exact Slope.sum (F := fun μ y => ∑ ν, G μ ν * Y y (μ::ν::l))
    fun μ => Slope.sum (F := fun ν y => G μ ν * Y y (μ::ν::l))
      fun ν => Slope.left _ (h _ (by simp; omega))

omit [FiniteDimensional ℝ E] in
theorem crossed_rule (G : Metric) (b : Slot) (l : Word) (hl : 4 ≤ l.length) :
    ProductRule E (fun X Y => crossed G X Y b l) := by
  unfold crossed
  apply ProductRule.left
  apply ProductRule.sum
  intro μ
  apply ProductRule.sum
  intro ν
  apply ProductRule.left
  apply ProductRule.sum
  intro i
  apply ProductRule.sum
  intro j
  apply ProductRule.sum
  intro k
  exact ProductRule.coordinate _ le_rfl (by simp; omega)

omit [FiniteDimensional ℝ E] in
theorem metric_rule (G : Metric) (a b c d : Slot) :
    ProductRule E (fun X Y => metricSymP G (block X []) (block Y []) a b c d) := by
  have hm (i j k l) : ProductRule E
      (fun X Y => metricM G (block X []) (block Y []) i j k l) := by
    unfold metricM
    repeat' first | apply ProductRule.sum; intro
    exact ProductRule.coordinate _ le_rfl le_rfl
  have hp : ProductRule E (fun X Y => metricP G (block X []) (block Y []) a b c d) := by
    unfold metricP
    apply ProductRule.add
    · apply ProductRule.neg
      unfold metricB
      repeat' first | apply ProductRule.sum; intro
      exact ProductRule.coordinate _ le_rfl le_rfl
    apply ProductRule.left
    apply ProductRule.sub
    · exact hm a b c d
    · exact hm a b d c
  simp only [metricSymP,div_eq_inv_mul]
  apply ProductRule.left
  apply ProductRule.add
  · exact hp
  · apply ProductRule.swap
    exact hp

variable (ho : IsOpen O) (hv : hg.VacuumOn O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p))

include ha ho hv hp

theorem single_step (b : Slot) {l : Word} (hl : 4 ≤ l.length) :
    trace (inverse g e) (entries hg e) (b::l) - trace (inverse g e) (pre [b] (entries hg e)) l =
      crossed (inverse g e) (entries hg e) (entries hg e) b l := by
  rw [← (vacuum ha hg ho hv hp e).combined b l]
  unfold trace
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have h₁ := adjacent ha hg ho hp e [μ] ν b hl
  rw [distribute_cons,distribute_nil] at h₁
  have h₂ := exchange ha hg e μ b (l := ν::l) (by simp; omega)
  rw [← mul_sub]
  apply congrArg (inverse g e μ ν * ·)
  exact (sub_add_sub_cancel _ _ _).symm.trans (congrArg₂ (· + ·) h₁ h₂)

theorem commuted_step (A : Word) (b : Slot) {l : Word} (hl : 4 ≤ l.length) :
    trace (inverse g e) (pre A (entries hg e)) (b::l) -
      trace (inverse g e) (pre (A ++ [b]) (entries hg e)) l =
      distribute A fun P Q => crossed (inverse g e) (pre P (entries hg e))
        (pre Q (entries hg e)) b l := by
  have he : pre (A ++ [b]) (entries hg e) = pre [b] (pre A (entries hg e)) := by
    funext w
    simp [pre]
  rw [he]
  refine propagate_product ha hg ho (F := fun G X => trace G X (b::l) - trace G (pre [b] X) l)
    (B := fun G X Y => crossed G X Y b l) ?_ (fun G => crossed_rule G b l hl)
    (fun q hq f => single_step ha hg ho hv hq f b hl) A p hp e
  intro G x v Y D h
  exact (trace_rule G (b::l) (by simp; omega) h).sub (trace_rule G l hl (h.prepend [b]))

theorem commuted_base (A : Word) (a b c d : Slot) :
    trace (inverse g e) (pre A (entries hg e)) [a,b,c,d] =
      productList (inverse g e) (entries hg e) A a b c d := by
  have he (X : Jet) (l : Word) : block (pre l X) [] = block X l := rfl
  have ht := propagate_product ha hg ho (F := fun G X => trace G X [a,b,c,d])
    (B := fun G X Y => metricSymP G (block X []) (block Y []) a b c d)
    (fun G => trace_rule G _ le_rfl) (fun G => metric_rule G _ _ _ _)
    (fun q hq f => (vacuum ha hg ho hv hq f).curvature_wave a b c d
      fun μ i ν j => exchange ha hg f μ i (l := [ν,j,c,d]) le_rfl) A p hp e
  simpa only [he,productList] using ht

end Curvature.Registration.Prefix.Commute
