import Curvature.Bel.LapseDeformation.Region

/-!
# Acceleration of the unit normal to a smooth clock

Lemma 19.46 (`st:fd021-1:lapse-deformation`). Local smooth
representatives and the actual extended-chart target retain all
tangent directions at a boundary point.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel
open Chart

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {t n : M → ℝ} {T : ∀ p : M, TangentSpace I p}

theorem lapse_deformation (hg : IsLorentzian I g)
    (ht : SmoothScalar I t) (hn : SmoothScalar I n)
    (hp : ∀ p, 0 < n p) (hT : SmoothField I T)
    (hu : ∀ p, g p (T p) (T p) = -1)
    (hf : ∀ p X, g p (T p) X = -n p * mvfderiv I t p X)
    (p : M) (X Z : TangentSpace I p) (hz : mvfderiv I t p Z = 0) :
    g p (hg.vectorDerivative T p X) (T p) = 0 ∧
    g p (hg.vectorDerivative T p (T p)) Z = mvfderiv I (Real.log ∘ n) p Z ∧
    (g p (T p) X = 0 ↔ mvfderiv I t p X = 0) := by
  let c := extChartAt I p
  let x := c p
  let A := chartD I p p
  have hc : p ∈ c.source := mem_extChartAt_source _
  have hx : x ∈ c.target := mem_extChartAt_target _
  obtain ⟨_,hg'⟩ := hg.representative_spec p
  obtain ⟨τ,U,hτ⟩ := ht p p hc
  obtain ⟨m,V,hm⟩ := hn p p hc
  obtain ⟨Y,W,hY⟩ := hT p p hc
  have hm₀ : m x = n p := hm.agrees p hc hm.mem
  have hp₀ : 0 < m x := hm₀.symm ▸ hp p
  have hY₀ : Y x = A (T p) := hY.eval hc hY.mem
  have h₀ : ∀ᶠ y in 𝓝[c.target] x,
      hg.representative p y (Y y) (Y y) = -1 ∧
      ∀ v, hg.representative p y (Y y) v = -m y * fderiv ℝ τ y v := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hg'.metric.isOpen.mem_nhds hg'.mem),mem_nhdsWithin_of_mem_nhds (hτ.isOpen.mem_nhds hτ.mem),
        mem_nhdsWithin_of_mem_nhds (hm.isOpen.mem_nhds hm.mem),
        mem_nhdsWithin_of_mem_nhds (hY.isOpen.mem_nhds hY.mem)] with y hy hy' hyτ hym hyY
    obtain ⟨q,hq,rfl⟩ := c.surjOn hy
    rw [hY.eval hq hyY,hg'.eval hq hy',hu]
    refine ⟨rfl,fun v => ?_⟩
    obtain ⟨v,rfl⟩ := (chartD_invertible I hq).surjective v
    rw [hg'.eval hq hy',hf,hm.agrees q hq hym,hτ.deriv hq hyτ]
    rfl
  have dm := (hm.smooth.contDiffAt (hm.isOpen.mem_nhds hm.mem)).differentiableAt (by simp)
  have hz' : fderiv ℝ τ x (A Z) = 0 := by rw [hτ.deriv hc hτ.mem] at hz; exact hz
  have he := LapseDeformation.chart (uniqueDiffWithinAt_extChartAt_target p) hx
    hg'.metric hg'.mem ((hY.smooth.contDiffAt (hY.isOpen.mem_nhds hY.mem)).differentiableAt
      (by simp)) dm (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)) hp₀
      (h₀.mono fun _ hy => hy.1) (h₀.mono fun _ hy => hy.2) (A X) (A Z) hz'
  have hv (v : TangentSpace I p) :
      A (hg.vectorDerivative T p v) =
        fderiv ℝ Y x (A v) + christoffel (hg.representative p) x (A v) (Y x) := by
    change chartD I p p (vectorDerivativeInChart I p (hg.representative p) T p v) = _
    rw [hY.vectorDerivativeInChart_apply hc,(chartD_invertible I hc).self_apply_inverse]
  have hlog : ScalarRepresentative I (Real.log ∘ n) p p (Real.log ∘ m)
      (V ∩ m ⁻¹' Ioi 0) := by
    refine ⟨hm.smooth.continuousOn.isOpen_inter_preimage hm.isOpen isOpen_Ioi,
      ⟨hm.mem,hp₀⟩,(hm.smooth.mono inter_subset_left).log (fun y hy => ne_of_gt hy.2),
      fun z hz hy => congrArg Real.log (hm.agrees z hz hy.1)⟩
  have hl : mvfderiv I (Real.log ∘ n) p Z = (m x)⁻¹ * fderiv ℝ m x (A Z) := by
    rw [hlog.deriv hc hlog.mem, (Real.hasDerivAt_log hp₀.ne').comp_hasFDerivAt x dm.hasFDerivAt |>.fderiv]
    rfl
  have hX : g p (T p) X = 0 ↔ mvfderiv I t p X = 0 := by
    rw [hf]
    simp [(hp p).ne']
  refine ⟨?_,?_,hX⟩
  · rw [← hg'.eval hc hg'.mem]
    change hg.representative p x (A _) (A _) = 0
    rw [hv,← hY₀]
    exact he.1
  · rw [hl,← hg'.eval hc hg'.mem]
    change hg.representative p x (A _) (A _) = _
    rw [hv,← hY₀]
    exact he.2

end Manifold
end Curvature.Bel
