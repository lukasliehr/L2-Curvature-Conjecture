import Curvature.Geometry.ClockTransport
import Curvature.Geometry.MetricDefinitions.Core

/-!
# Embedded levels and the clock velocity in coordinates

The inclusion of a smooth level has image precisely the clock kernel. Its
differential is used on every level input, including at a temporal face.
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
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : BilinearField I M} {t : M → ℝ} {a p : M}

omit [IsManifold J 1 N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The clock differential kills the image of a level inclusion. -/
theorem level_tangent_in_kernel (ht : SmoothScalar I t) {ι : N → M} {q : N}
    (hi : MDifferentiableAt J I ι q) {c : ℝ} (hc : ∀ y, t (ι y) = c)
    (v : TangentSpace J q) : mvfderiv I t (ι q) (mfderiv J I ι q v) = 0 := by
  have H := mfderiv_comp_apply q (ht.mdifferentiable (ι q)) hi v
  have he : t ∘ ι = fun _ => c := funext hc
  change mfderiv I 𝓘(ℝ, ℝ) t (ι q) (mfderiv J I ι q v) = 0
  rw [← H, he, mfderiv_const]
  rfl

namespace SmoothMetric

omit [FiniteDimensional ℝ F] in
/-- At each point of a codimension-one immersed level, the full tangent image
is the kernel of the real clock, with no exception at an included cap. -/
theorem level_tangent (hg : SmoothMetric I g) (ht : SmoothScalar I t)
    {ι : N → M} {q : N} (hi : MDifferentiableAt J I ι q)
    (hinj : Function.Injective (mfderiv J I ι q))
    (hd : finrank ℝ F + 1 = finrank ℝ E)
    {c : ℝ} (hc : ∀ y, t (ι y) = c) (hT : clockSquare I g t (ι q) < 0) :
    LinearMap.range (mfderiv J I ι q).toLinearMap =
      LinearMap.ker (mvfderiv I t (ι q)).toLinearMap := by
  obtain ⟨e, _⟩ := chartD_invertible I (mem_extChartAt_source (ι q))
  letI : FiniteDimensional ℝ (TangentSpace I (ι q)) := e.symm.toLinearEquiv.finiteDimensional
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact level_tangent_in_kernel ht hi hc v
  · let d := (mvfderiv I t (ι q)).toLinearMap
    have hs : Function.Surjective d := by
      intro r
      refine ⟨r • normalVelocity I g t (ι q), ?_⟩
      change mvfderiv I t (ι q) _ = _
      rw [map_smul, hg.normalVelocity_clock hT, smul_eq_mul, mul_one]
    have hr := d.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, tangent_finrank (I := I)] at hr
    rw [LinearMap.finrank_range_of_inj (f := (mfderiv J I ι q).toLinearMap) hinj,
      tangent_finrank (I := J)]
    change finrank ℝ (LinearMap.ker d) ≤ finrank ℝ F
    omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {k : ι}
    {G : E → Form E} {U : Set E}

/-- Gradient components when one coordinate is the clock. -/
theorem gradient_coord (hg : SmoothMetric I g) (A : MetricRepresentative I g a p G U)
    (hc : mvfderiv I t p = (b.coord k).toContinuousLinearMap.comp (chartD I a p))
    (i : ι) :
    b.repr (chartD I a p (gradient I g t p)) i = (gram (G (extChartAt I a p)) b)⁻¹ i k := by
  unfold gradient
  rw [hc]
  exact hg.inverse_entry A b i k

theorem clockSquare_coord (hg : SmoothMetric I g) (A : MetricRepresentative I g a p G U)
    (hc : mvfderiv I t p = (b.coord k).toContinuousLinearMap.comp (chartD I a p)) :
    clockSquare I g t p = (gram (G (extChartAt I a p)) b)⁻¹ k k := by
  rw [clockSquare, hg.gradient_pairing t, hc]
  exact hg.gradient_coord A hc k

/-- The components of the clock velocity are `g^{i0} / g^{00}`. -/
theorem velocity_coord (hg : SmoothMetric I g) (A : MetricRepresentative I g a p G U)
    (hc : mvfderiv I t p = (b.coord k).toContinuousLinearMap.comp (chartD I a p))
    (ht : clockSquare I g t p < 0) (i : ι) :
    b.repr (chartD I a p (normalVelocity I g t p)) i =
      (gram (G (extChartAt I a p)) b)⁻¹ i k / (gram (G (extChartAt I a p)) b)⁻¹ k k := by
  rw [normalVelocity_eq ht, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    hg.gradient_coord A hc, hg.clockSquare_coord A hc, div_eq_mul_inv, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem velocity_time_coord (hg : SmoothMetric I g)
    (hc : mvfderiv I t p = (b.coord k).toContinuousLinearMap.comp (chartD I a p))
    (ht : clockSquare I g t p < 0) :
    b.repr (chartD I a p (normalVelocity I g t p)) k = 1 := by
  have H := hg.normalVelocity_clock ht
  rw [hc] at H
  exact H

omit [Fintype ι] in
/-- With negative unit time row and zero mixed entries the coordinate time
vector, clock velocity and unit normal all agree. -/
theorem normal_at_unit_time_row (hg : SmoothMetric I g) (A : MetricRepresentative I g a p G U)
    (hc : mvfderiv I t p = (b.coord k).toContinuousLinearMap.comp (chartD I a p))
    (hrow : ∀ i, G (extChartAt I a p) (b k) (b i) = if i = k then -1 else 0) :
    lapse I g t p = 1 ∧ chartD I a p (normal I g t p) = b k ∧
      chartD I a p (normalVelocity I g t p) = b k := by
  have hD : chartD I a p (gradient I g t p) = -b k := by
    rw [gradient, hc, hg.inverse_map A]
    apply (A.metric.invertible _ A.mem).injective
    rw [(A.metric.invertible _ A.mem).self_apply_inverse, map_neg]
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change b.repr (b i) k = -G (extChartAt I a p) (b k) (b i)
    rw [hrow i]
    by_cases h : i = k <;> simp [h]
  have hq : clockSquare I g t p = -1 := by
    rw [clockSquare, hg.gradient_pairing, hc, ContinuousLinearMap.comp_apply, hD]
    change b.repr (-b k) k = -1
    simp
  have hn : lapse I g t p = 1 := by simp [lapse, hq]
  have hT : chartD I a p (normal I g t p) = b k := by
    rw [normal, hn, map_smul, hD, neg_smul, one_smul, neg_neg]
  exact ⟨hn, hT, by rw [normalVelocity, hn, one_smul, hT]⟩

end SmoothMetric

end Curvature
