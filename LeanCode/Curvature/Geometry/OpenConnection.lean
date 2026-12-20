import Curvature.Geometry.RegularSections

/-!
# Connections on open sets

The open-set laws of `st:geometry:connection-def` and the existence part of
`sc:geometry:levi-civita`. Local sections are total representatives with
smoothness required on the stated domain. An operator is evaluated only on
that domain and respects equality there.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Atlas

/-- A representative of a tangent field in the boundaryless model. -/
abbrev TangentField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] := ∀ p : M, TangentSpace 𝓘(ℝ, E) p

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {U : Set M}
    {X X' Y Y' Z : TangentField E M}

local notation "I" => 𝓘(ℝ, E)

/-- Regularity of a tangent section on a given open set. -/
abbrev SmoothOn (X : TangentField E M) (U : Set M) : Prop :=
  ContMDiffOn I (I).tangent ∞ (T% X) U

/-- The derivative of a scalar along a vector field. -/
def act (X : TangentField E M) (f : M → ℝ) (p : M) : ℝ := mvfderiv I f p (X p)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem act_coord (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {f : M → ℝ} {a : E → ℝ} (he : f =ᶠ[𝓝 p] a ∘ χ) (ha : DifferentiableAt ℝ a (χ p))
    (X : TangentField E M) :
    act X f p = fderiv ℝ a (χ p) (differential hχ hp (X p)) := by
  have hd := he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))
  have hdχ := (contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ ha.mdifferentiableAt hdχ, mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd (X p)

/-- The connection axioms on the module of sections over `U`. The output is
specified up to equality on `U`, independently of the representatives used. -/
structure IsConnectionOn (D : TangentField E M → TangentField E M → TangentField E M)
    (U : Set M) : Prop where
  isOpen : IsOpen U
  smooth : ∀ {X Y}, SmoothOn X U → SmoothOn Y U → SmoothOn (D X Y) U
  congr : ∀ {X X' Y Y'}, SmoothOn X U → SmoothOn Y U →
    (∀ p ∈ U, X p = X' p) → (∀ p ∈ U, Y p = Y' p) → ∀ p ∈ U, D X Y p = D X' Y' p
  left : ∀ {X X' Y} {f : M → ℝ}, SmoothOn X U → SmoothOn X' U → SmoothOn Y U →
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U → ∀ p ∈ U,
    D (f • X + X') Y p = f p • D X Y p + D X' Y p
  right : ∀ {X Y Y'}, SmoothOn X U → SmoothOn Y U → SmoothOn Y' U → ∀ (c : ℝ) p, p ∈ U →
    D X (Y + c • Y') p = D X Y p + c • D X Y' p
  leibniz : ∀ {X Y} {f : M → ℝ}, SmoothOn X U → SmoothOn Y U → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U →
    ∀ p ∈ U, D X (f • Y) p = act X f p • Y p + f p • D X Y p

/-- Compatibility and vanishing torsion are the additional Levi-Civita laws. -/
structure IsLeviCivitaOn (D : TangentField E M → TangentField E M → TangentField E M)
    (g : BilinearField I M) (U : Set M) : Prop extends IsConnectionOn D U where
  torsion : ∀ {X Y}, SmoothOn X U → SmoothOn Y U →
    ∀ p ∈ U, D X Y p - D Y X p = mlieBracket I X Y p
  compatible : ∀ {X Y Z}, SmoothOn X U → SmoothOn Y U → SmoothOn Z U →
    ∀ p ∈ U, act X (fun q => g q (Y q) (Z q)) p =
      g p (D X Y p) (Z p) + g p (Y p) (D X Z p)

variable [FiniteDimensional ℝ E] {g : BilinearField 𝓘(ℝ, E) M}

namespace SmoothMetric

/-- The geometric connection evaluated on two sections. -/
def cov (hg : SmoothMetric I g) (X Y : TangentField E M) (p : M) : TangentSpace I p :=
  hg.vectorDerivative Y p (X p)

/-- Restriction to every smaller open set and independence of extensions off a
domain follow from this germ property. -/
theorem cov_congr (hg : SmoothMetric I g) (hX : X p = X' p)
    (hY : ∀ᶠ q in 𝓝 p, Y q = Y' q) : hg.cov X Y p = hg.cov X' Y' p := by
  have he : vectorEntry I p Y =ᶠ[𝓝 (extChartAt I p p)] vectorEntry I p Y' := by
    have hc : ContinuousAt (extChartAt I p).symm (extChartAt I p p) :=
      (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds
        (mem_extChartAt_target p))
    have h' : ∀ᶠ q in 𝓝 ((extChartAt I p).symm (extChartAt I p p)), Y q = Y' q := by
      rwa [extChartAt_to_inv]
    filter_upwards [hc.tendsto.eventually h'] with z hz
    exact congrArg (chartD I p _) hz
  have ht := (isOpen_extChartAt_target («I» := I) p).mem_nhds (mem_extChartAt_target p)
  unfold cov vectorDerivative vectorDerivativeInChart
  simp only [fderivWithin_of_mem_nhds ht, he.fderiv_eq (𝕜 := ℝ), hY.self_of_nhds, hX]

theorem cov_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) (X : TangentField E M) :
    vectorCoords χ (hg.cov X Y) (χ p) = vectorDeriv (christoffel (coefficients χ g))
      (vectorCoords χ X) (vectorCoords χ Y) (χ p) := by
  rw [vectorCoords_apply hχ hp, cov, hg.vectorDerivative_inChart hχ hp hY, vectorDeriv,
    vectorCoords_apply hχ hp, vectorCoords_apply hχ hp]

theorem cov_smooth (hg : SmoothMetric I g) (ho : IsOpen U)
    (hX : SmoothOn X U) (hY : SmoothOn Y U) : SmoothOn (hg.cov X Y) U := by
  letI := FiniteDimensional.complete ℝ E
  apply (regularOn_iff_coords (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω)) ho).mpr
  intro χ hχ
  apply (contDiffOn_vectorDeriv (χ.isOpen_inter_preimage_symm ho)
    ((hg.chart_metric hχ).smooth_christoffel.mono inter_subset_left)
    (vectorCoords_regularOn hχ (by simp) ho hX)
    (vectorCoords_regularOn hχ (by simp) ho hY)).congr
  intro z hz
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hu : p ∈ U := by
    have H : χ.symm (χ p) ∈ U := hz.2
    rwa [χ.left_inv hp] at H
  exact hg.cov_inChart hχ hp
    ((hY.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp)) X

theorem cov_torsion (hg : SmoothMetric I g)
    (hX : MDifferentiableAt I (I).tangent (T% X) p)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) :
    hg.cov X Y p - hg.cov Y X p = mlieBracket I X Y p := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  apply (differential hχ hp).injective
  rw [map_sub, ← vectorCoords_apply hχ hp, ← vectorCoords_apply hχ hp,
    hg.cov_inChart hχ hp hY, hg.cov_inChart hχ hp hX,
    (hg.chart_metric hχ).torsion_free ((chartAt E p).map_source hp), chart_bracket hχ hp hX hY]
  rfl

theorem cov_compatible (hg : SmoothMetric I g) (X : TangentField E M)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p)
    (hZ : MDifferentiableAt I (I).tangent (T% Z) p) :
    act X (fun q => g q (Y q) (Z q)) p =
      g p (hg.cov X Y p) (Z p) + g p (Y p) (hg.cov X Z p) := by
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  let A (z : E) := coefficients χ g z (vectorCoords χ Y z) (vectorCoords χ Z z)
  have he : (fun q => g q (Y q) (Z q)) =ᶠ[𝓝 p] A ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hp] with z hz
    unfold A
    rw [Function.comp_apply, coefficients_apply hχ hz, vectorCoords_apply hχ hz,
      vectorCoords_apply hχ hz, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hm := hg.chart_metric hχ
  have hdy := differentiableAt_vectorCoords hχ hp hY
  have hdz := differentiableAt_vectorCoords hχ hp hZ
  have hq := χ.map_source hp
  have hd := (hm.smooth.contDiffAt (χ.open_target.mem_nhds hq)).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ A (χ p) := (hd.clm_apply hdy).clm_apply hdz
  have hr (U V : TangentField E M) :
      g p (U p) (V p) = coefficients χ g (χ p) (vectorCoords χ U (χ p)) (vectorCoords χ V (χ p)) := by
    rw [coefficients_apply hχ hp, vectorCoords_apply hχ hp, vectorCoords_apply hχ hp,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [act_coord hχ hp he ha, hr (hg.cov X Y) Z, hr Y (hg.cov X Z),
    hg.cov_inChart hχ hp hY, hg.cov_inChart hχ hp hZ, ← vectorCoords_apply hχ hp X]
  exact hm.vector_compatible hq _ hdy hdz

theorem cov_linear_direction (hg : SmoothMetric I g) (f : M → ℝ)
    (X X' Y : TangentField E M) (p : M) :
    hg.cov (f • X + X') Y p = f p • hg.cov X Y p + hg.cov X' Y p := by
  change hg.vectorDerivative Y p (f p • X p + X' p) = _
  rw [map_add, map_smul]
  rfl

theorem cov_linear_field (hg : SmoothMetric I g) (X : TangentField E M)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p)
    (hY' : MDifferentiableAt I (I).tangent (T% Y') p) (c : ℝ) :
    hg.cov X (Y + c • Y') p = hg.cov X Y p + c • hg.cov X Y' p := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  have hh : MDifferentiableAt I (I).tangent (T% (Y + c • Y')) p :=
    mdifferentiableAt_add_section hY hY'.smul_const_section
  have he : vectorCoords (chartAt E p) (Y + c • Y') =
      vectorCoords (chartAt E p) Y + c • vectorCoords (chartAt E p) Y' := by
    funext z
    unfold vectorCoords
    rw [mpullback_add_apply, mpullback_const_smul_apply]
    rfl
  apply (differential hχ hp).injective
  rw [map_add, map_smul, ← vectorCoords_apply hχ hp, ← vectorCoords_apply hχ hp,
    ← vectorCoords_apply hχ hp, hg.cov_inChart hχ hp hh,
    hg.cov_inChart hχ hp hY, hg.cov_inChart hχ hp hY', he,
    vectorDeriv_add_smul _ _ (differentiableAt_vectorCoords hχ hp hY)
      (differentiableAt_vectorCoords hχ hp hY')]

theorem cov_leibniz (hg : SmoothMetric I g) (X : TangentField E M)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    hg.cov X (f • Y) p = act X f p • Y p + f p • hg.cov X Y p := by
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  have hh : MDifferentiableAt I (I).tangent (T% (f • Y)) p := hf.smul_section hY
  have he : vectorCoords χ (f • Y) = (f ∘ χ.symm) • vectorCoords χ Y := by
    funext z
    unfold vectorCoords
    rw [mpullback_smul_apply]
    rfl
  have hfi : MDifferentiableAt I 𝓘(ℝ, ℝ) f (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have hfc := (hfi.comp (χ p)
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
      (by simp))).differentiableAt
  apply (differential hχ hp).injective
  rw [map_add, map_smul, map_smul, ← vectorCoords_apply hχ hp, ← vectorCoords_apply hχ hp,
    ← vectorCoords_apply hχ hp, hg.cov_inChart hχ hp hh, hg.cov_inChart hχ hp hY, he,
    vectorDeriv_leibniz _ _ hfc (differentiableAt_vectorCoords hχ hp hY),
    vectorCoords_action hχ hp hf, Function.comp_apply, χ.left_inv hp]
  rfl

/-- On every open set the same geometric formula gives a torsion-free metric
connection. Equality on a smaller open set follows from `cov_congr`. -/
theorem isLeviCivitaOn (hg : SmoothMetric I g) (ho : IsOpen U) :
    IsLeviCivitaOn hg.cov g U where
  isOpen := ho
  smooth hX hY := hg.cov_smooth ho hX hY
  congr _ _ he hf p hp := hg.cov_congr (he p hp)
    (eventually_of_mem (ho.mem_nhds hp) (fun q hq => hf q hq))
  left _ _ _ _ p _ := hg.cov_linear_direction _ _ _ _ p
  right _ hY hY' c p hp := hg.cov_linear_field _
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY'.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) c
  leibniz _ hY hf p hp := hg.cov_leibniz _
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  torsion hX hY p hp := hg.cov_torsion
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  compatible _ hY hZ p hp := hg.cov_compatible _
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))

end SmoothMetric

end Curvature
