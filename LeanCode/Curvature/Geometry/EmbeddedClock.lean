import Curvature.Geometry.Levels
import Curvature.DivCurl.Vacuum.Basic

/-!
# The clock normal on embedded levels

Part 19, `st:wave-atlas:normal-field` and `st:fm203-1:isometry`.
This file relates the smooth ambient normal and the geometric derivative to
`Hypersurface.derivativeAlong` and `Hypersurface.secondForm`. The map into the
ambient manifold can meet a boundary face.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart DivCurl

variable {E F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H K L : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {A : ModelWithCorners ℝ B L}
    {M N S : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace S]
    [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace L S]
    {X : ∀ p : M, TangentSpace I p} {j : S → M} {p : S}
    {g : BilinearField I M} {h : BilinearField J N} {t : M → ℝ} {t' : N → ℝ}

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- An ambient field with smooth open representatives has smooth chart components
along every smooth inclusion. -/
theorem SmoothField.restricted_smooth (hX : SmoothField I X) (hj : ContMDiff A I ∞ j) (a : M) :
    ContMDiffOn A 𝓘(ℝ, E) ∞ (fun z => chartD I a (j z) (X (j z)))
      (j ⁻¹' (extChartAt I a).source) := by
  intro z hz
  obtain ⟨Y, U, C⟩ := hX (j z) a hz
  have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) (j z) :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H a).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hY := contMDiffAt_iff_contDiffAt.mpr (C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem))
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hY.comp (j z) hc).comp z (hj z)).congr_of_eventuallyEq
  filter_upwards [(hj z).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hz),
    (hc.continuousAt.comp (hj z).continuousAt).preimage_mem_nhds (C.isOpen.mem_nhds C.mem)]
    with q hq hU
  exact (C.eval hq hU).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Restricting a local ambient derivative agrees with taking the geometric derivative
of the restricted field, including along an embedding into an attained face. -/
theorem SmoothMetric.derivativeAlong_local (hg : SmoothMetric I g)
    (hj : MDifferentiableAt A I j p) {Y : E → E} {U : Set E}
    (C : VectorRepresentative I X (j p) (j p) Y U) (u : TangentSpace A p) :
    Hypersurface.derivativeAlong A I hg j (fun z => X (j z)) p u =
      hg.vectorDerivative X (j p) (mfderiv A I j p u) := by
  let χ := extChartAt I (j p)
  have hp := mem_extChartAt_source (I := I) (j p)
  have hc : MDifferentiableAt I 𝓘(ℝ, E) χ (j p) :=
    mdifferentiableAt_extChartAt (mem_chart_source H _)
  let Z (z : S) := chartD I (j p) (j z) (X (j z))
  have he : Z =ᶠ[𝓝 p] Y ∘ χ ∘ j := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hp),
      (hc.continuousAt.comp hj.continuousAt).preimage_mem_nhds (C.isOpen.mem_nhds C.mem)]
      with q hq hU
    exact (C.eval hq hU).symm
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Y ((χ ∘ j) p) :=
    ((C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt
      (by simp)).mdifferentiableAt
  have hd := he.mfderiv_eq (I := A) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp _ hD (hc.comp p hj), mfderiv_eq_fderiv, mfderiv_comp _ hc hj] at hd
  rw [SmoothMetric.vectorDerivative, C.vectorDerivativeInChart_apply hp,
    C.eval hp C.mem, Hypersurface.derivativeAlong]
  let D : TangentSpace A p →L[ℝ] E := mfderiv A 𝓘(ℝ, E) Z p
  have heD : D = (fderiv ℝ Y (χ (j p))).comp
      ((chartD I (j p) (j p)).comp (mfderiv A I j p)) := hd
  change (chartD I (j p) (j p)).inverse
    (D u + christoffel (hg.representative (j p)) (χ (j p))
      (chartD I (j p) (j p) (mfderiv A I j p u)) (Z p)) = _
  rw [heD]
  rfl

/-- Restricting the ambient derivative agrees with taking the geometric derivative
of the restricted field, including along an embedding into an attained face. -/
theorem SmoothMetric.derivativeAlong_restrict (hg : SmoothMetric I g)
    (hj : MDifferentiableAt A I j p) (hX : SmoothField I X) (u : TangentSpace A p) :
    Hypersurface.derivativeAlong A I hg j (fun z => X (j z)) p u =
      hg.vectorDerivative X (j p) (mfderiv A I j p u) := by
  obtain ⟨_,_,C⟩ := hX (j p) (j p) (mem_extChartAt_source _)
  exact hg.derivativeAlong_local hj C u

omit [FiniteDimensional ℝ E] in
/-- The past clock gradient determines the future normal for any supplied
orientation, expressed by local timelike reference fields. -/
theorem normal_future_oriented (o : TimeOrientation I g) (htime : ∀ q, clockSquare I g t q < 0)
    (hpast : ∀ q, o.future q (-gradient I g t q)) (q : M) :
    o.future q (normal I g t q) := by
  obtain ⟨_, S, _, hq, _, hs⟩ := o.local_reference q
  have h := (hs q hq).2
  have hn := ((h _).mp (hpast q)).2
  apply (h _).mpr
  refine ⟨(normal_future (htime q)).1, ?_⟩
  rw [normal, neg_smul, ← smul_neg, map_smul (g q), smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (lapse_pos (htime q)) hn

/-- The level second fundamental form is the restriction of the ambient
clock formula to the image of the tangent differential. -/
theorem SmoothMetric.level_secondForm (hg : SmoothMetric I g) (ht : SmoothScalar I t)
    (htime : ∀ q, clockSquare I g t q < 0) (hj : MDifferentiableAt A I j p)
    (u v : TangentSpace A p) :
    Hypersurface.secondForm A I hg j (fun z => normal I g t (j z)) p u v =
      hg.secondForm t (j p) (mfderiv A I j p u) (mfderiv A I j p v) := by
  rw [Hypersurface.secondForm_apply, hg.derivativeAlong_restrict hj (hg.smooth_normal ht htime)]
  rfl

/-- Smoothness, orientation, orthogonality and positivity on an immersed level.
Every conclusion applies on the full level without deleting the time caps. -/
theorem IsLorentzian.level_normal [FiniteDimensional ℝ B] (hg : IsLorentzian I g)
    (o : TimeOrientation I g) (ht : SmoothScalar I t) (htime : ∀ q, clockSquare I g t q < 0)
    (hpast : ∀ q, o.future q (-gradient I g t q))
    (hj : ContMDiff A I ∞ j) (hinj : ∀ q, Function.Injective (mfderiv A I j q))
    {c : ℝ} (hc : ∀ y, t (j y) = c) :
    let T := fun z => normal I g t (j z)
    (∀ a, ContMDiffOn A 𝓘(ℝ, E) ∞ (fun z => chartD I a (j z) (T z))
      (j ⁻¹' (extChartAt I a).source)) ∧
    (∀ z, o.future (j z) (T z)) ∧
    (∀ z, g (j z) (T z) (T z) = -1) ∧
    (∀ z u, g (j z) (T z) (mfderiv A I j z u) = 0) ∧
    (∀ z u, u ≠ 0 → 0 < inducedField A I j g z u u) := by
  refine ⟨(hg.smooth_normal ht htime).restricted_smooth hj,
    fun z => normal_future_oriented o htime hpast (j z),
    fun z => normal_unit (htime (j z)), ?_, ?_⟩
  · intro z u
    exact hg.normal_orthogonal
      (level_tangent_in_kernel ht (hj.mdifferentiable (by simp) z) hc u)
  · intro z u hu
    obtain ⟨_, hb⟩ := hg.frame (j z)
    exact hg.level_pos hb (htime (j z))
      (level_tangent_in_kernel ht (hj.mdifferentiable (by simp) z) hc u)
      ((map_ne_zero_iff _ (hinj z)).mpr hu)

section Transport

variable {B' : Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B']
    {L' : Type*} [TopologicalSpace L'] {A' : ModelWithCorners ℝ B' L'}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace L' S']
    {Φ : M → N} {ψ : S → S'} {j' : S' → N}

theorem SmoothMetric.normal_future_map
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (ht' : SmoothScalar J t')
    (hclock : ∀ z, mvfderiv I (t' ∘ Φ) z = mvfderiv I t z)
    (o : TimeOrientation I g) (o' : TimeOrientation J h)
    (hT : ∀ z, clockSquare I g t z < 0) (hT' : ∀ z, clockSquare J h t' z < 0)
    (hP : ∀ z, o.future z (-gradient I g t z)) (hP' : ∀ z, o'.future z (-gradient J h t' z))
    (q : M) :
    o.future q (normal I g t q) ∧
    o'.future (Φ q) (mfderiv I J Φ q (normal I g t q)) ∧
    mfderiv I J Φ q (normal I g t q) = normal J h t' (Φ q) := by
  have H := hg.normal_map hh hΦ he hdim hiso ht' hclock q
  exact ⟨normal_future_oriented o hT hP q, H.symm ▸ normal_future_oriented o' hT' hP' (Φ q), H⟩

/-- If the level embeddings correspond under the isometry, their actual induced
metrics and second forms pull back under the same level map. The two ambient
manifolds may have different boundary models. -/
theorem SmoothMetric.embedded_level_transport [FiniteDimensional ℝ B] [FiniteDimensional ℝ B']
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (ht : SmoothScalar I t) (ht' : SmoothScalar J t')
    (hclock : ∀ z, mvfderiv I (t' ∘ Φ) z = mvfderiv I t z)
    (hT : ∀ z, clockSquare I g t z < 0) (hT' : ∀ z, clockSquare J h t' z < 0)
    (hj : MDifferentiableAt A I j p) (hψ : MDifferentiableAt A A' ψ p)
    (hj' : MDifferentiableAt A' J j' (ψ p)) (hmatch : Φ ∘ j = j' ∘ ψ)
    (u v : TangentSpace A p) :
    inducedField A I j g p u v =
      inducedField A' J j' h (ψ p) (mfderiv A A' ψ p u) (mfderiv A A' ψ p v) ∧
    Hypersurface.secondForm A I hg j (fun z => normal I g t (j z)) p u v =
      Hypersurface.secondForm A' J hh j' (fun z => normal J h t' (j' z)) (ψ p)
        (mfderiv A A' ψ p u) (mfderiv A A' ψ p v) := by
  have H (w : TangentSpace A p) :
      mfderiv I J Φ (j p) (mfderiv A I j p w) =
        mfderiv A' J j' (ψ p) (mfderiv A A' ψ p w) := by
    rw [← mfderiv_comp_apply p (hΦ (j p)) hj, hmatch, mfderiv_comp_apply p hj' hψ]
  have hq : Φ (j p) = j' (ψ p) := congrFun hmatch p
  constructor
  · rw [inducedField_apply, inducedField_apply, hiso, H, H, hq]
  · rw [hg.level_secondForm ht hT hj, hh.level_secondForm ht' hT' hj',
      hg.secondForm_map hh hΦ he hdim hiso ht' hclock ht hT hT', H, H, hq]

end Transport

end Curvature
