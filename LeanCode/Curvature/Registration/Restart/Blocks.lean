import Curvature.Introduction.Development.Shift

/-!
# Metric and lapse in the original labels after a clock translation

For `st:P0-match:causal:restart`, the spatial map at time τ on the
restart projects to the old spatial map at time s + τ. Use the cut
inclusion to compare the pullbacks. No derivative outside either
time interval is involved.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace X N]
    {J K L : Time.Domain} {g : BilinearField I M}
    {t : M → ℝ} {F : ℝ × N → M}
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)

include h in
theorem shifted_blocks (C : TimeCut.Structure I t K) (hK : K.carrier ⊆ J.carrier)
    {G : ℝ × N → Cut t K} {s : ℝ} (he : ∀ τ : L, ∀ x, (G (τ.val,x)).val = F (s + τ.val,x)) :
    letI := C.charts
    ∀ Q : Parametrization R (C.metric g) L (shiftedClock (restricted t K) s) G, ∀ τ : L,
      Q.metric τ.val = P.metric (s + τ.val) ∧ ∀ x, Q.rate x τ.val = P.rate x (s + τ.val) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J) hK
  letI := leafManifold (t := t) (K := K) (J := J) hK
  intro Q τ
  constructor
  · have hf : Subtype.val ∘ ambient G τ.val = ambient F (s + τ.val) := funext (he τ)
    funext x
    ext v w
    rw [metric,metric,← hf,inducedField_apply,inducedField_apply,C.metric_apply,
      mfderiv_comp _ (C.smooth.mdifferentiable (by simp) _)
        ((Q.smooth _ τ.property).mdifferentiable (by simp) _)]
    rfl
  · intro x
    exact ((C.temporalSpace h hK).shifted_lapse s (G (τ.val,x))).trans
      ((C.lapse h.slab.metric h.slab.clock _).trans (congrArg (lapse I g t) (he τ x)))

end Curvature.Temporal.Parametrization
