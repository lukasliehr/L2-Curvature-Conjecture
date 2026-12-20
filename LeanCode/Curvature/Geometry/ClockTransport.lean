import Curvature.Geometry.Clock

/-!
# Isometries and temporal geometry

Part 19, `st:wave-atlas:normal-field` and the temporal assertions of
`st:fm203-1:isometry`. The two clocks may differ by an additive constant.
Their differentials are compared by the actual manifold map.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Observer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] [IsManifold I 1 M] [IsManifold J 1 N]
    {g : BilinearField I M} {h : BilinearField J N} {t : M → ℝ} {t' : N → ℝ}
    {p : M} {Φ : M → N}

theorem SmoothScalar.mdifferentiable (ht : SmoothScalar I t) : MDifferentiable I 𝓘(ℝ, ℝ) t := by
  intro p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨τ, D, B⟩ := ht p p hp
  have hτ := ((B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt
    (by simp)).mdifferentiableAt
  have hα : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  apply (hτ.comp p hα).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (B.isOpen.mem_nhds B.mem)] with y hy hD
  exact (B.agrees _ hy hD).symm

omit [IsManifold I 1 M] in
/-- The clock-defined normal is future according to the clock cone. -/
theorem normal_future (ht : clockSquare I g t p < 0) :
    g p (normal I g t p) (normal I g t p) < 0 ∧
      g p (-gradient I g t p) (normal I g t p) < 0 := by
  rw [normal_unit ht, normal, map_neg, neg_apply, map_smul, smul_eq_mul, neg_mul, neg_neg]
  exact ⟨neg_one_lt_zero, mul_neg_of_pos_of_neg (lapse_pos ht) ht⟩

/-- The clock kernel inherits the positive form on the spatial complement. -/
theorem SmoothMetric.level_pos [FiniteDimensional ℝ E] (hg : SmoothMetric I g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (TangentSpace I p)} {k : ι}
    (hb : LorentzFrame (g p).toBilinForm b k) (ht : clockSquare I g t p < 0)
    {u : TangentSpace I p} (hu : mvfderiv I t p u = 0) (h0 : u ≠ 0) : 0 < g p u u := by
  have H := hb.observer_pos (hg.symm p) (normal_unit ht) h0
  rw [form_apply, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    hg.symm p u (normal I g t p), hg.normal_orthogonal hu, mul_zero, add_zero] at H
  exact H

namespace SmoothMetric

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (ht' : SmoothScalar J t')
    (hclock : ∀ z, mvfderiv I (t' ∘ Φ) z = mvfderiv I t z)

include hΦ ht' hclock in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] in
theorem clock_map (p : M) (u : TangentSpace I p) :
    mvfderiv I t p u = mvfderiv J t' (Φ p) (mfderiv I J Φ p u) := by
  rw [← hclock]
  exact mfderiv_comp_apply p (ht'.mdifferentiable (Φ p)) (hΦ p) u

include hg hh hΦ he hdim hiso ht' hclock

theorem gradient_map (p : M) :
    mfderiv I J Φ p (gradient I g t p) = gradient J h t' (Φ p) := by
  apply hh.nondegenerate
  ext w
  obtain ⟨u, rfl⟩ := (hg.differential_invertible hh hΦ he hdim hiso p).surjective w
  rw [← hiso, hg.gradient_pairing, hh.gradient_pairing, clock_map hΦ ht' hclock]

theorem clockSquare_map (p : M) : clockSquare I g t p = clockSquare J h t' (Φ p) := by
  rw [clockSquare, clockSquare, hiso, hg.gradient_map hh hΦ he hdim hiso ht' hclock]

theorem lapse_map (p : M) : lapse I g t p = lapse J h t' (Φ p) := by
  rw [lapse, lapse, hg.clockSquare_map hh hΦ he hdim hiso ht' hclock]

theorem normal_map (p : M) :
    mfderiv I J Φ p (normal I g t p) = normal J h t' (Φ p) := by
  rw [normal, normal, map_smul, hg.lapse_map hh hΦ he hdim hiso ht' hclock,
    hg.gradient_map hh hΦ he hdim hiso ht' hclock]

theorem normalVelocity_map (p : M) :
    mfderiv I J Φ p (normalVelocity I g t p) = normalVelocity J h t' (Φ p) := by
  rw [normalVelocity, normalVelocity, map_smul, hg.lapse_map hh hΦ he hdim hiso ht' hclock,
    hg.normal_map hh hΦ he hdim hiso ht' hclock]

/-- The level tangent hyperplanes are carried onto one another. -/
theorem level_map (p : M) :
    mfderiv I J Φ p '' {u | mvfderiv I t p u = 0} =
      {w | mvfderiv J t' (Φ p) w = 0} := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (clock_map hΦ ht' hclock p u).symm.trans hu
  · intro hw
    obtain ⟨u, rfl⟩ := (hg.differential_invertible hh hΦ he hdim hiso p).surjective w
    exact ⟨u, (clock_map hΦ ht' hclock p u).trans hw, rfl⟩

/-- Equality of the second forms in corresponding level directions. The identity
already holds on arbitrary ambient vectors and hence on the two clock kernels. -/
theorem secondForm_map (ht : SmoothScalar I t)
    (hT : ∀ z, clockSquare I g t z < 0) (hT' : ∀ z, clockSquare J h t' z < 0)
    (p : M) (u v : TangentSpace I p) :
    hg.secondForm t p u v =
      hh.secondForm t' (Φ p) (mfderiv I J Φ p u) (mfderiv I J Φ p v) := by
  rw [secondForm, secondForm, hiso,
    hg.vectorDerivative_map hh hΦ he hdim hiso (hg.smooth_normal ht hT)
      (hh.smooth_normal ht' hT') (hg.normal_map hh hΦ he hdim hiso ht' hclock)]

end SmoothMetric

end Curvature
