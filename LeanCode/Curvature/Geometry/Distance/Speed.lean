import Curvature.Geometry.Distance.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Speeds of paths in a given smooth Riemannian metric

The norm uses the given bilinear field. Differentiation within the closed
interval gives the continuous extension to each endpoint. The unrestricted
derivative has the same length integral. See `st:geometry:riemannian-distance`.
-/

noncomputable section

open Set Manifold Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

local notation "T" => (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- Speed away from subdivision points. -/
def speed (γ : ℝ → M) (t : ℝ) : ℝ :=
  letI : RiemannianBundle T := hg.tangentMetric
  ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1‖

theorem speed_eq (γ : ℝ → M) (t : ℝ) :
    hg.speed γ t = Real.sqrt (g (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)) :=
  hg.tangent_norm _ _

theorem speed_nonneg (γ : ℝ → M) (t : ℝ) : 0 ≤ hg.speed γ t := by
  rw [hg.speed_eq]
  exact Real.sqrt_nonneg _

/-- The extension of the speed by the two one-sided derivatives. -/
def speedWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : ℝ :=
  letI : RiemannianBundle T := hg.tangentMetric
  ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ s t 1‖

variable {γ : ℝ → M} {a b c : ℝ}

omit [FiniteDimensional ℝ E] in
theorem continuousOn_velocity (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t)
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)) (Icc a b) := by
  let v : ℝ → TangentBundle 𝓘(ℝ) ℝ := fun t ↦ TotalSpace.mk' ℝ t 1
  have hv : Continuous v :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  have h := hγ.continuousOn_tangentMapWithin le_rfl
    (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc hab))
  exact h.comp hv.continuousOn (fun t ht ↦ ht)

theorem continuousOn_speedWithin (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) :
    ContinuousOn (hg.speedWithin γ (Icc a b)) (Icc a b) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContinuousRiemannianBundle E T :=
    ⟨hg.bundleMetric.inner, hg.bundleMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let v := fun t ↦ mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1
  have h := continuousOn_velocity hab hγ
  have he := ContinuousOn.inner_bundle (F := E) (E := T) (b := γ) (v := v) (w := v) h h
  change ContinuousOn (fun t ↦ ‖v t‖) (Icc a b)
  simp_rw [norm_eq_sqrt_real_inner]
  exact he.sqrt

theorem integrableOn_speed (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) :
    IntegrableOn (hg.speed γ) (Icc a b) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hi := (hg.continuousOn_speedWithin h hγ).integrableOn_compact
    (μ := volume) isCompact_Icc
  unfold IntegrableOn at hi ⊢
  rw [← restrict_Ioo_eq_restrict_Icc] at hi ⊢
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [speedWithin, speed, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- The library path length in the local Riemannian bundle. -/
def elength (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle T := hg.tangentMetric
  pathELength 𝓘(ℝ, E) γ a b

theorem elength_eq (γ : ℝ → M) (a b : ℝ) :
    hg.elength γ a b = ∫⁻ t in Icc a b, ENNReal.ofReal (hg.speed γ t) := by
  letI : RiemannianBundle T := hg.tangentMetric
  rw [elength, pathELength_eq_lintegral_mfderiv_Icc]
  simp only [speed, ofReal_norm]

theorem elength_of_integrable (hi : IntegrableOn (hg.speed γ) (Icc a b)) :
    hg.elength γ a b = ENNReal.ofReal (∫ t in Icc a b, hg.speed γ t) := by
  rw [hg.elength_eq, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (hg.speed_nonneg γ))]

theorem elength_add (γ : ℝ → M) (hab : a ≤ b) (hbc : b ≤ c) :
    hg.elength γ a b + hg.elength γ b c = hg.elength γ a c := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact pathELength_add (I := 𝓘(ℝ, E)) (γ := γ) hab hbc

theorem edist_le_elength (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) :
    hg.edist (γ a) (γ b) ≤ hg.elength γ a b := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

theorem exists_smooth_lt {x y : M} {r : ℝ≥0∞} (h : hg.edist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) ∧ hg.elength γ 0 1 < r := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact exists_lt_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) h

end Curvature.IsRiemannian
