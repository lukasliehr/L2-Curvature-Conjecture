import Curvature.Atoms.WeakRegular.Section
import Curvature.Atoms.WeakRegular.SmoothTrace

/-!
# Scalar and ambient derivative lengths on the null face

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). Use the
unscaled generator as one input direction. The other two inputs belong
to the clock section. Every output uses the ambient observer norm.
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

/-- Both arguments of this form are tangent to the face. -/
def derivativePair (U : Along J j) (p : M) : LinearMap.BilinForm ℝ (TangentSpace A p) :=
  let D := (Hypersurface.derivativeAlong A J h.metric.toSmoothMetric j U p).toLinearMap
  (h.observer p).comp D D

def derivativeLength (U : Along J j) (p : M) : ℝ :=
  Real.sqrt (h.faceTrace p (h.derivativePair U p))

theorem derivativeLength_sq (U : Along J j) (p : M) :
    h.derivativeLength U p ^ 2 = h.faceTrace p (h.derivativePair U p) := by
  apply Real.sq_sqrt
  apply Finset.sum_nonneg
  intro i _
  let v := Hypersurface.derivativeAlong A J h.metric.toSmoothMetric j U p
    ((h.faceMetric_frame p).choose i)
  change 0 ≤ h.observer p v v
  by_cases hv : v = 0
  · simp [hv]
  exact (h.metric.observer_positive (normal_unit (h.timelike _)) hv).le

/-- Scalar derivative along the normalized generator. -/
def Lf (f : M → ℝ) (p : M) : ℝ := mvfderiv A f p (h.generator p)

/-- The section gradient length, expressed by removing the generator
contribution to the trace. -/
def sectionGradient (f : M → ℝ) (p : M) : ℝ :=
  let u := (mvfderiv A f p).toLinearMap
  Real.sqrt (h.faceTrace p (u.smulRight u) - h.Lf f p ^ 2)

variable (s : ℝ)
local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)
local notation "D" => mfderiv S A ι
local notation "γ" => inducedField S J (j ∘ ι) g

/-- The formula holds for every orthonormal basis at either cap or on
an interior section. -/
theorem derivativeLength_section (U : Along J j) (p : P) :
    letI := (h.charts s).charted
    let d := Hypersurface.derivativeAlong A J h.metric.toSmoothMetric j U p.val
    let k := h.observer p.val
    ∀ b : Basis (Fin 2) ℝ (TangentSpace S p), OrthoFrame (γ p).toBilinForm b →
      h.derivativeLength U p.val ^ 2 =
        k (d (h.generator p.val)) (d (h.generator p.val)) +
          ∑ i, k (d (D p (b i))) (d (D p (b i))) := by
  letI := (h.charts s).charted
  intro d k b hb
  exact (h.derivativeLength_sq U p.val).trans (h.trace_section s p _ b hb)

/-- For a smooth function the norm uses the derivative of the
restriction to the actual section, with the induced metric. -/
theorem sectionGradient_sq {f : M → ℝ} (hf : ContMDiff A R ∞ f) (p : P) :
    letI := (h.charts s).charted
    ∀ b : Basis (Fin 2) ℝ (TangentSpace S p), OrthoFrame (γ p).toBilinForm b →
      h.sectionGradient f p.val ^ 2 =
        ∑ i, (mvfderiv S (f ∘ ι) p (b i)) ^ 2 := by
  letI := (h.charts s).charted
  intro b hb
  have he (v : TangentSpace S p) : mvfderiv S (f ∘ ι) p v =
      mvfderiv A f p.val (D p v) :=
    DFunLike.congr_fun (mfderiv_comp p (hf.mdifferentiable (by simp) _)
      ((h.charts s).smooth.mdifferentiable (by simp) p)) v
  let u := (mvfderiv A f p.val).toLinearMap
  have ht := h.trace_section s p (u.smulRight u) b hb
  change h.faceTrace p.val (u.smulRight u) = (h.Lf f p.val * h.Lf f p.val) +
    ∑ i, mvfderiv A f p.val (D p (b i)) * mvfderiv A f p.val (D p (b i)) at ht
  change Real.sqrt (h.faceTrace p.val (u.smulRight u) - h.Lf f p.val ^ 2) ^ 2 = _
  simp only [ht,he,← sq,add_sub_cancel_left]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Curvature.Atoms.NullFace
