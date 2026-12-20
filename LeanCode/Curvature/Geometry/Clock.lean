import Curvature.Geometry.Connection
import Curvature.Geometry.InverseMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Temporal gradients, lapse and level geometry

The clock is a real function on the ambient manifold, including both time faces.
Its differential is the actual manifold differential. In the clock orientation,
the future normal is the negative lapse times the gradient.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p a : M} {t : M → ℝ} {τ : E → ℝ} {D : Set E}

/-- A local open extension of a real function in an ambient chart. -/
structure ScalarRepresentative (I : ModelWithCorners ℝ E H) (t : M → ℝ)
    (a p : M) (τ : E → ℝ) (D : Set E) : Prop where
  isOpen : IsOpen D
  mem : extChartAt I a p ∈ D
  smooth : ContDiffOn ℝ ∞ τ D
  agrees : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ D → τ (extChartAt I a z) = t z

/-- Smoothness by open extension, including at a time face. -/
def SmoothScalar (I : ModelWithCorners ℝ E H) (t : M → ℝ) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source → ∃ τ D, ScalarRepresentative I t a p τ D

variable [IsManifold I 1 M] in

theorem ScalarRepresentative.deriv (hτ : ScalarRepresentative I t a p τ D)
    {z : M} (hz : z ∈ (extChartAt I a).source) (hd : extChartAt I a z ∈ D) :
    mvfderiv I t z = (fderiv ℝ τ (extChartAt I a z)).comp (chartD I a z) := by
  have he : τ ∘ (extChartAt I a) =ᶠ[𝓝 z] t := by
    filter_upwards [extChartAt_source_mem_nhds' hz,
      (continuousAt_extChartAt' hz).preimage_mem_nhds (hτ.isOpen.mem_nhds hd)] with y hy hD
    exact hτ.agrees _ hy hD
  have hα : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) z :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have ht := ((hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hd)).differentiableAt
    (by simp)).mdifferentiableAt
  have H := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp _ ht hα, mfderiv_eq_fderiv] at H
  ext u
  exact DFunLike.congr_fun H.symm u

/-- Raising the clock differential with the ambient metric. -/
def gradient (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (p : M) : TangentSpace I p :=
  (g p).inverse (mvfderiv I t p)

/-- Squared Lorentzian length of the gradient. -/
def clockSquare (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (p : M) : ℝ := g p (gradient I g t p) (gradient I g t p)

/-- Positive lapse on a temporal clock. -/
def lapse (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ) (p : M) : ℝ :=
  (Real.sqrt (-clockSquare I g t p))⁻¹

/-- Unit normal in the future direction determined by the clock. -/
def normal (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (p : M) : TangentSpace I p :=
  -lapse I g t p • gradient I g t p

/-- Velocity in real clock time. -/
def normalVelocity (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (p : M) : TangentSpace I p :=
  lapse I g t p • normal I g t p

variable {g : BilinearField I M}

theorem lapse_pos (ht : clockSquare I g t p < 0) : 0 < lapse I g t p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht))

theorem lapse_sq (ht : clockSquare I g t p < 0) :
    lapse I g t p ^ 2 = (-clockSquare I g t p)⁻¹ := by
  rw [lapse, inv_pow, Real.sq_sqrt (neg_nonneg.mpr ht.le)]

theorem normal_unit (ht : clockSquare I g t p < 0) :
    g p (normal I g t p) (normal I g t p) = -1 := by
  rw [normal, map_smul (g p), smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    neg_mul_neg, ← sq, lapse_sq ht]
  change (-clockSquare I g t p)⁻¹ * clockSquare I g t p = -1
  rw [inv_neg, neg_mul, inv_mul_cancel₀ ht.ne]

theorem normalVelocity_eq (ht : clockSquare I g t p < 0) :
    normalVelocity I g t p = (clockSquare I g t p)⁻¹ • gradient I g t p := by
  rw [normalVelocity, normal, smul_smul, mul_neg, ← sq, lapse_sq ht, inv_neg, neg_neg]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

namespace SmoothMetric

theorem gradient_pairing (hg : SmoothMetric I g) (t : M → ℝ) (p : M) (v : TangentSpace I p) :
    g p (gradient I g t p) v = mvfderiv I t p v := by
  rw [gradient, (hg.invertible p).self_apply_inverse]

theorem normal_orthogonal (hg : SmoothMetric I g) {v : TangentSpace I p}
    (hv : mvfderiv I t p v = 0) : g p (normal I g t p) v = 0 := by
  rw [normal, map_smul (g p), smul_apply, hg.gradient_pairing, hv, smul_zero]

theorem normalVelocity_clock (hg : SmoothMetric I g) (ht : clockSquare I g t p < 0) :
    mvfderiv I t p (normalVelocity I g t p) = 1 := by
  rw [normalVelocity_eq ht, map_smul, smul_eq_mul, ← hg.gradient_pairing]
  exact inv_mul_cancel₀ ht.ne

/-- A timelike gradient determines a smooth normal in every ambient chart.
The extension neighbourhood is shrunk so the square root has positive argument. -/
theorem smooth_normal (hg : SmoothMetric I g) (ht : SmoothScalar I t)
    (htime : ∀ p, clockSquare I g t p < 0) : SmoothField I (normal I g t) := by
  letI := FiniteDimensional.complete ℝ E
  intro p a ha
  obtain ⟨G, U, A⟩ := hg.local_extension p a ha
  obtain ⟨τ, D, B⟩ := ht p a ha
  let L := U ∩ D
  have ho : IsOpen L := A.metric.isOpen.inter B.isOpen
  let Y (y : E) := (G y).inverse (fderiv ℝ τ y)
  let r (y : E) := -G y (Y y) (Y y)
  have hy : ContDiffOn ℝ ∞ Y L :=
    (A.metric.smooth_inverse.mono inter_subset_left).clm_apply
      ((B.smooth.fderiv_of_isOpen B.isOpen (by simp)).mono inter_subset_right)
  have hr : ContDiffOn ℝ ∞ r L :=
    (((A.metric.smooth.mono inter_subset_left).clm_apply hy).clm_apply hy).neg
  have hY (z : M) (hz : z ∈ (extChartAt I a).source) (hL : extChartAt I a z ∈ L) :
      chartD I a z (gradient I g t z) = Y (extChartAt I a z) := by
    rw [gradient, B.deriv hz hL.2]
    exact hg.inverse_map (show MetricRepresentative I g a z G U from
      ⟨hz, hL.1, A.metric, A.agrees⟩) _
  have hR (z : M) (hz : z ∈ (extChartAt I a).source) (hL : extChartAt I a z ∈ L) :
      r (extChartAt I a z) = -clockSquare I g t z := by
    unfold r
    rw [← hY z hz hL, A.eval hz hL.1]
    rfl
  let W := L ∩ r ⁻¹' Ioi 0
  have hw : IsOpen W := hr.continuousOn.isOpen_inter_preimage ho isOpen_Ioi
  have hm : extChartAt I a p ∈ L := ⟨A.mem, B.mem⟩
  have hp : 0 < r (extChartAt I a p) := by rw [hR p ha hm]; exact neg_pos.mpr (htime p)
  refine ⟨fun y => -(Real.sqrt (r y))⁻¹ • Y y, W, hw, ⟨hm, hp⟩, ?_, ?_⟩
  · apply hw.contDiffOn_iff.mpr
    intro y h
    have H : 0 < r y := h.2
    exact (((hr.contDiffAt (ho.mem_nhds h.1)).sqrt H.ne').inv
      (Real.sqrt_pos.mpr H).ne').neg.smul (hy.contDiffAt (ho.mem_nhds h.1))
  · intro y h
    obtain ⟨z, hz, rfl⟩ := (extChartAt I a).surjOn h.1
    dsimp only
    rw [vectorEntry_apply hz, normal, map_smul, hR z hz h.2.1, hY z hz h.2.1]
    rfl

/-- Restrict to vectors in the clock kernel to obtain the level second form. -/
def secondForm (hg : SmoothMetric I g) (t : M → ℝ) (p : M) (u v : TangentSpace I p) : ℝ :=
  -g p (hg.vectorDerivative (normal I g t) p u) v

end SmoothMetric

end Curvature
