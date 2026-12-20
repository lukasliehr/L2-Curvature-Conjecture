import Curvature.Geometry.MetricExtension

/-!
# From local scalar extensions to one ambient metric

The face convention of `st:coarea:conventions` provides local extensions of
coordinate components. A finite intersection supplies one domain for all entries.
-/

open Module Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]

/-- Rebuild a continuous bilinear form using a basis and arbitrary coordinate values. -/
def fromEntries (b : Basis ι ℝ E) (a : ι → ι → ℝ) : Form E :=
  ∑ i, ∑ j, a i j • ((b.coord i).toContinuousLinearMap.smulRight
    (b.coord j).toContinuousLinearMap)

theorem fromEntries_apply (b : Basis ι ℝ E) (a : ι → ι → ℝ) (u v : E) :
    fromEntries b a u v = ∑ i, ∑ j, a i j * (b.repr u i * b.repr v j) := by
  simp only [fromEntries, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rfl

theorem fromEntries_eq (b : Basis ι ℝ E) (g : Form E) :
    fromEntries b (fun i j => g (b i) (b j)) = g := by
  ext u v
  rw [fromEntries_apply]
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scalar extensions may have different open domains for every pair of indices. -/
theorem exists_form_extension (b : Basis ι ℝ E)
    {g : E → Form E} {s : Set E} {x : E}
    (h : ∀ i j, ∃ (U : Set E) (a : E → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ a U ∧
      EqOn a (fun y => g y (b i) (b j)) (s ∩ U)) :
    ∃ (U : Set E) (G : E → Form E), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      EqOn G g (s ∩ U) := by
  choose D a hD hx ha he using h
  let U := ⋂ i, ⋂ j, D i j
  have hU (i j) : U ⊆ D i j := fun y hy => mem_iInter.mp (mem_iInter.mp hy i) j
  let G (y : E) := fromEntries b (fun i j => a i j y)
  refine ⟨U, G, isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hD i)),
    mem_iInter.mpr (fun i => mem_iInter.mpr (hx i)), ?_, ?_⟩
  · unfold G fromEntries
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact ((ha i j).mono (hU i j)).smul contDiffOn_const
  · intro y hy
    have H (i j) : a i j y = g y (b i) (b j) := he i j ⟨hy.1, hU i j hy.2⟩
    unfold G
    simp_rw [H]
    exact fromEntries_eq b (g y)

/-- Metric extension in `st:zp-s208:cap-jets`, directly from smooth scalar component
extensions. The resulting forms are congruent to the original form at `x` on an
open neighbourhood, so their signatures agree. -/
theorem exists_metric_extension_of_entries (b : Basis ι ℝ E)
    {g : E → Form E} {s : Set E} {x : E} (hx : x ∈ s)
    (h : ∀ i j, ∃ (U : Set E) (a : E → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ a U ∧
      EqOn a (fun y => g y (b i) (b j)) (s ∩ U))
    (hs : ∀ y ∈ s, ∀ u v, g y u v = g y v u) (hinv : (g x).IsInvertible) :
    ∃ (V : Set E) (G : E → Form E), x ∈ V ∧ IsMetricOn G V ∧ EqOn G g (s ∩ V) ∧
      ∀ y ∈ V, ∃ P : E ≃ₗ[ℝ] E, ∀ u v, G y u v = g x (P u) (P v) := by
  obtain ⟨U, F, hU, hxU, hF, he⟩ := exists_form_extension b h
  have hx' : x ∈ s ∩ U := ⟨hx, hxU⟩
  have hsf (y : E) (hy : y ∈ s ∩ U) (u v : E) : F y u v = F y v u := by
    rw [he hy, hs y hy.1]
  obtain ⟨V, G, hxV, hVU, hm, heG, hP⟩ := exists_metric_extension hU hx' hF hsf
    (show (F x).IsInvertible by rwa [he hx'])
  rw [he hx'] at hP
  exact ⟨V, G, hxV, hm, fun y hy => (heG hy).trans (he ⟨hy.1, hVU hy.2⟩), hP⟩

end Curvature.Chart
