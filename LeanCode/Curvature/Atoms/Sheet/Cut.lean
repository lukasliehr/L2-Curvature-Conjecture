import Curvature.Atoms.Sheet.Gradient
import Curvature.Geometry.TimeCut.Restriction
import Curvature.Geometry.TimeCut.Transport

/-!
# Optical phases on a time window

For the windows `[r,s]` of `st:strategyoftheproof:bootstrap` and the trims of
`st:fd156-1:faces`. The restriction of a phase to the cut of a temporal slab at a smaller time
interval is a phase on the cut. Its spatial gradient, lapse, generator and section gradients are
the original ones, the areas of the sections agree, and the level measures of the cut are the
restrictions of the level measures of the slab.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.TimeCut.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t f : M → ℝ} {K : Time.Domain}
    (C : Structure I t K)

local notation "R₄" => (𝓡∂ 4)

theorem scalar_deriv (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) :
    letI := C.charts
    ∀ v : TangentSpace R₄ p, mvfderiv R₄ (f ∘ Subtype.val) p v =
      mvfderiv I f p.val (mfderiv R₄ I Subtype.val p v) := by
  letI := C.charts
  exact fun v => mfderiv_comp_apply p (hf p.val) (C.smooth.mdifferentiable (by simp) p) v

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M}
    (hg : IsLorentzian I g)

include hg

/-- The gradient of every scalar restricts. -/
theorem scalar_gradient (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) : letI := C.charts
    mfderiv R₄ I Subtype.val p (Curvature.gradient R₄ (C.metric g) (f ∘ Subtype.val) p) =
      Curvature.gradient I g f p.val := by
  letI := C.charts
  letI := C.manifold
  apply hg.nondegenerate
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (C.invertible p).surjective w
  rw [← C.metric_apply,(C.metric_smooth hg).gradient_pairing,hg.toSmoothMetric.gradient_pairing]
  exact C.scalar_deriv hf p v

variable (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)

include ht

/-- The spatial gradient of every scalar restricts. -/
theorem slice_gradient (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) : letI := C.charts
    mfderiv R₄ I Subtype.val p
        (Coarea.sliceGradient R₄ (C.metric g) (restricted t K) (f ∘ Subtype.val) p) =
      Coarea.sliceGradient I g t f p.val := by
  letI := C.charts
  have hn := C.normal hg ht p
  rw [Coarea.sliceGradient,map_add,map_smul,C.scalar_gradient hg hf,C.scalar_deriv hf]
  exact congrArg (fun v => Curvature.gradient I g f p.val + mvfderiv I f p.val v • v) hn

theorem slope (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) : letI := C.charts
    Coarea.slope R₄ (C.metric g) (restricted t K) (f ∘ Subtype.val) p =
      Coarea.slope I g t f p.val := by
  letI := C.charts
  exact congrArg (fun v => √(g p.val v v)) (C.slice_gradient hg ht hf p)

end Curvature.TimeCut.Structure

namespace Curvature.Coarea

open TimeCut (Cut restricted leafCharts leafManifold)
open Temporal (Leaf inclusion)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t u f : M → ℝ} {J K : Time.Domain}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (C : TimeCut.Structure I t K) (hs : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)

local notation "R₄" => (𝓡∂ 4)
local notation "S₃" => 𝓘(ℝ,X)

namespace NullSetting

variable (h : NullSetting (V := X) I g J t (Leaf J t) (inclusion J t) u)

include hs h

/-- The restriction of a phase to a time window. -/
theorem cut :
    letI := C.charts
    letI := leafCharts (t := t) hK
    NullSetting (V := X) R₄ (C.metric g) K (restricted t K) (Leaf K (restricted t K))
      (inclusion K (restricted t K)) (u ∘ Subtype.val) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  refine ⟨(C.temporalSpace hs hK).slab,h.smooth_t.comp C.extensions,h.smooth_u.comp C.extensions,
    fun p hp => h.regular p.val ?_⟩
  have H := C.slice_gradient h.metric h.clock h.smooth_u.mdifferentiable p
  rw [hp,map_zero] at H
  exact H.symm

theorem cut_b (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    (h.cut C hs hK).b p = h.b p.val := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  exact congrArg Inv.inv (C.slope h.metric h.clock h.smooth_u.mdifferentiable p)

theorem cut_N (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    mfderiv R₄ I Subtype.val p ((h.cut C hs hK).N p) = h.N p.val := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  rw [N,map_smul,h.cut_b C hs hK]
  exact congrArg (fun v => -h.b p.val • v)
    (C.slice_gradient h.metric h.clock h.smooth_u.mdifferentiable p)

theorem cut_L (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    mfderiv R₄ I Subtype.val p ((h.cut C hs hK).L p) = h.L p.val := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  rw [L,map_add,h.cut_N C hs hK]
  exact congrArg (· + h.N p.val) (C.normal h.metric h.clock p)

theorem cut_n (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    (h.cut C hs hK).n p = h.n p.val := by
  letI := C.charts
  exact C.lapse h.metric h.clock p

theorem cut_optical (ho : h.Optical) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    (h.cut C hs hK).Optical := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  intro p
  rw [h.cut_b C hs hK,← ho p.val]
  refine (C.scalar_deriv h.smooth_u.mdifferentiable p _).trans ?_
  exact congrArg (mvfderiv I u p.val) (C.normal h.metric h.clock p)

/-- The section gradients of scalars restrict. -/
theorem cut_angular (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    mfderiv R₄ I Subtype.val p ((h.cut C hs hK).angular (f ∘ Subtype.val) p) =
      h.angular f p.val := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  have hg := C.slice_gradient h.metric h.clock hf p
  rw [angular,map_sub,map_smul,C.metric_apply,h.cut_N C hs hK,hg]
  rfl

theorem cut_angularLength (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : Cut t K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    (h.cut C hs hK).angularLength (f ∘ Subtype.val) p = h.angularLength f p.val := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  exact congrArg (fun v => √(g p.val v v)) (h.cut_angular C hs hK hf p)

end NullSetting

include hs in
/-- The restriction of a signed phase to a time window. -/
theorem SignedPhase.cut {σ : ℝ}
    (h : SignedPhase (V := X) I g J t (Leaf J t) (inclusion J t) σ u) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    SignedPhase (V := X) R₄ (C.metric g) K (restricted t K) (Leaf K (restricted t K))
      (inclusion K (restricted t K)) σ (u ∘ Subtype.val) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  have hs' := C.slope h.metric h.clock h.smooth_u.mdifferentiable
  refine ⟨(C.temporalSpace hs hK).slab,h.smooth_t.comp C.extensions,h.smooth_u.comp C.extensions,
    h.sign,fun p => (h.slope_pos p.val).trans_eq (hs' p).symm,fun p => ?_⟩
  refine (C.scalar_deriv h.smooth_u.mdifferentiable p _).trans ?_
  refine (congrArg (mvfderiv I u p.val) (C.normal h.metric h.clock p)).trans ?_
  exact (h.signed p.val).trans (congrArg (-σ * ·) (hs' p).symm)

end Curvature.Coarea
