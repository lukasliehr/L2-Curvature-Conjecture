import Curvature.Measure.Coarea.Signed
import Curvature.ProductSlab.Pullback

/-!
# Restriction of a signed phase

For `st:fd156-1:product` and `st:fd156-1:faces`. Along a local isometry the spatial gradient,
the unit direction, the normalized generator and the screen gradient of a scalar have the original
ones as images, and a signed phase restricts to a signed phase.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.Etale

open Coarea (sliceGradient slope oriented TemporalSlab NullSetting SignedPhase)

variable {E H M F K N V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {Φ : N → M}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField I M} {t u f : M → ℝ} (h : Etale J I Φ)

include h

theorem sliceGradient (hg : SmoothMetric I g) (ht : SmoothScalar I t) (hf : SmoothScalar I f)
    (p : N) : mfderiv J I Φ p (Coarea.sliceGradient J (inducedField J I Φ g) (t ∘ Φ) (f ∘ Φ) p) =
      Coarea.sliceGradient I g t f (Φ p) := by
  rw [Coarea.sliceGradient,map_add,map_smul,h.gradient hg hf,h.normal hg ht,
    h.deriv hf.mdifferentiable,h.normal hg ht]
  rfl

theorem slope (hg : SmoothMetric I g) (ht : SmoothScalar I t) (hf : SmoothScalar I f)
    (p : N) : Coarea.slope J (inducedField J I Φ g) (t ∘ Φ) (f ∘ Φ) p =
      Coarea.slope I g t f (Φ p) := by
  rw [Coarea.slope,inducedField_apply,h.sliceGradient hg ht hf]
  rfl

variable {D D' : Time.Domain} {P : D → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {P' : D' → Type*}
    [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace V' (P' r)] {j' : ∀ r, P' r → N}

/-- A signed phase restricts to every temporal slab that maps to the given one. -/
theorem signed {σ : ℝ} (s : SignedPhase (V := V) I g D t P j σ u)
    (hs : TemporalSlab (V := V') J (inducedField J I Φ g) D' (t ∘ Φ) P' j') :
    SignedPhase (V := V') J (inducedField J I Φ g) D' (t ∘ Φ) P' j' σ (u ∘ Φ) where
  toTemporalSlab := hs
  smooth_t := h.scalar s.smooth_t
  smooth_u := h.scalar s.smooth_u
  sign := s.sign
  slope_pos p := by
    rw [h.slope s.metric.toSmoothMetric s.smooth_t s.smooth_u]
    exact s.slope_pos _
  signed p := by
    rw [h.deriv s.smooth_u.mdifferentiable,h.normal s.metric.toSmoothMetric s.smooth_t,
      h.slope s.metric.toSmoothMetric s.smooth_t s.smooth_u]
    exact s.signed _

section Null

variable (n : NullSetting (V := V) I g D t P j u)
    (n' : NullSetting (V := V') J (inducedField J I Φ g) D' (t ∘ Φ) P' j' (u ∘ Φ)) (p : N)

include n n'

theorem null_N : mfderiv J I Φ p (n'.N p) = n.N (Φ p) := by
  change mfderiv J I Φ p (-(Coarea.slope J (inducedField J I Φ g) (t ∘ Φ) (u ∘ Φ) p)⁻¹ •
    Coarea.sliceGradient J (inducedField J I Φ g) (t ∘ Φ) (u ∘ Φ) p) = _
  rw [map_smul,h.sliceGradient n.metric.toSmoothMetric n.smooth_t n.smooth_u,
    h.slope n.metric.toSmoothMetric n.smooth_t n.smooth_u]
  rfl

theorem null_L : mfderiv J I Φ p (n'.L p) = n.L (Φ p) := by
  rw [NullSetting.L,map_add,h.null_N n n']
  exact congrArg (· + n.N (Φ p)) (h.normal n.metric.toSmoothMetric n.smooth_t p)

/-- The derivative along the generator restricts. -/
theorem null_ray (hf : SmoothScalar I f) :
    mvfderiv J (f ∘ Φ) p (n'.L p) = mvfderiv I f (Φ p) (n.L (Φ p)) := by
  rw [h.deriv hf.mdifferentiable,h.null_L n n']

theorem null_angular (hf : SmoothScalar I f) :
    mfderiv J I Φ p (n'.angular (f ∘ Φ) p) = n.angular f (Φ p) := by
  rw [NullSetting.angular,map_sub,map_smul,inducedField_apply,
    h.sliceGradient n.metric.toSmoothMetric n.smooth_t hf,h.null_N n n']
  rfl

/-- The length of the screen gradient restricts. -/
theorem null_angularLength (hf : SmoothScalar I f) :
    n'.angularLength (f ∘ Φ) p = n.angularLength f (Φ p) := by
  rw [NullSetting.angularLength,inducedField_apply,h.null_angular n n' p hf]
  rfl

end Null
end Curvature.ProductSlab.Etale
