import Curvature.Atoms.WeakRegular.Lengths
import Curvature.Atoms.WeakRegular.Along

/-!
# Regularity of the derivative sizes

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). The
contractions for both ambient derivatives are smooth through the
caps. The first derivative along the lifted generator can itself
be read as a trace using the restricted clock-normal covector.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

open Hypersurface (derivativeAlong)

include h

theorem smooth_derivativeLength_sq (X : Along J j)
    (hx : ∀ {U : Set M} {V : ∀ p : M, TangentSpace A p},
      IsOpen U → SmoothInput V U → SmoothOutput J j
        (fun p => derivativeAlong A J h.metric.toSmoothMetric j X p (V p)) U) :
    ContMDiff A R ∞ (fun p => h.derivativeLength X p ^ 2) := by
  simp only [h.derivativeLength_sq]
  exact h.smooth_faceTrace (h.derivativePair X) fun ho hv hw =>
    h.smooth_observer ho (hx ho hv) (hx ho hw)

theorem smooth_L_sq : ContMDiff A R ∞ (fun p => h.derivativeLength h.L p ^ 2) :=
  h.smooth_derivativeLength_sq h.L fun ho hv r => h.smooth_generator_derivative r ho hv

theorem smooth_N_sq : ContMDiff A R ∞ (fun p => h.derivativeLength h.Nfield p ^ 2) :=
  h.smooth_derivativeLength_sq h.Nfield fun ho hv r => h.smooth_space_derivative r ho hv

theorem continuous_derivatives :
    Continuous (h.derivativeLength h.L) ∧ Continuous (h.derivativeLength h.Nfield) := by
  have he (X : Along J j) (p : M) :
      Real.sqrt (h.derivativeLength X p ^ 2) = h.derivativeLength X p :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  exact ⟨h.smooth_L_sq.continuous.sqrt.congr (fun p => he _ p),
    h.smooth_N_sq.continuous.sqrt.congr (fun p => he _ p)⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] in
private theorem generator_pair (p : M) (u : TangentSpace A p) :
    h.faceMetric p (h.generator p) u =
      -g (j p) (mfderiv A J j p u) (normal J g t (j p)) := by
  rw [h.faceMetric_apply,h.d_generator,h.orthogonal,h.pairing,zero_add,neg_one_mul]

theorem smooth_Lf {f : M → ℝ} (hf : ContMDiff A R ∞ f) : ContMDiff A R ∞ (h.Lf f) := by
  let Q (p : M) := (h.faceMetric p (h.generator p)).smulRight (mvfderiv A f p).toLinearMap
  have hs : ContMDiff A R ∞ (fun p => h.faceTrace p (Q p)) := by
    refine h.smooth_faceTrace Q ?_
    intro U V W ho hv hw
    have hu := h.smooth_pair_along ho (h.smooth_push ho hv) (h.smooth_clock_normal U)
    have hd := smooth_direction ho hf.contMDiffOn hw
    change ContMDiffOn A R ∞ (fun p =>
      h.faceMetric p (h.generator p) (V p) * mvfderiv A f p (W p)) U
    simp only [h.generator_pair]
    exact hu.neg.mul hd
  refine hs.congr fun p => ?_
  let b := (h.faceMetric_frame p).choose
  have hb : OrthoFrame (h.faceMetric p) b := (h.faceMetric_frame p).choose_spec
  symm
  change (∑ i, h.faceMetric p (h.generator p) (b i) * mvfderiv A f p (b i)) = mvfderiv A f p (h.generator p)
  simpa only [hb.coord,map_sum,map_smul,smul_eq_mul] using
    congrArg (mvfderiv A f p) (b.sum_repr (h.generator p))

theorem continuous_sectionGradient {f : M → ℝ} (hf : ContMDiff A R ∞ f) :
    Continuous (h.sectionGradient f) := by
  let u (p : M) := (mvfderiv A f p).toLinearMap
  have hs := h.smooth_faceTrace (fun p => (u p).smulRight (u p))
    (fun ho hv hw => (smooth_direction ho hf.contMDiffOn hv).mul
      (smooth_direction ho hf.contMDiffOn hw))
  exact (hs.continuous.sub ((h.smooth_Lf hf).continuous.pow 2)).sqrt

end Curvature.Atoms.NullFace
