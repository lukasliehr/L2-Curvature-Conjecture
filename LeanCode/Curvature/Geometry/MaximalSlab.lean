import Curvature.Geometry.MaximalSlab.Translate
import Curvature.Geometry.MaximalSlab.Measures

/-!
# Maximal slabs and their physical rescalings

Definition `st:global-maximal:slab`. The time faces, the translated
temporal spacetime, and the smooth normal maps are consequences of the
slab fields. The construction of the scaled slab applies to each positive
scale and in particular to every choice of a central physical time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}

theorem acceleration_pairing (s : J) (p : Leaf J t s) (v : TangentSpace S p) :
    (h.level s).spatial.flat p (acceleration (g := g) s p) v =
      (Tensor.oneFormEquiv _ ((h.level s).dlog p)) v := by
  rw [Level.dlog,LinearEquiv.apply_symm_apply]
  exact (h.level s).spatial.gradient_pairing _ _ _

theorem spatial_frame (s : J) (p : Leaf J t s) (B : Basis ι ℝ (TangentSpace S p))
    (hB : Observer.OrthoFrame (inducedField S A (inclusion J t s) g p).toBilinForm B)
    (T : Tensor (TangentSpace S p) m n) :
    (h.level s).spatial.tensorNorm T ^ 2 = ∑ i, (Tensor.components B m n T i) ^ 2 := by
  have he (i j) : (h.level s).spatial.flat p (B i) (B j) = if i = j then 1 else 0 := hB i j
  rw [IsRiemannian.tensorNorm,Tensor.metricNorm_ortho he,EuclideanSpace.real_norm_sq_eq]

theorem observer_frame (p : M) (B : Basis ι ℝ (TangentSpace A p))
    (hB : ∀ i j, h.metric.observerFlat (h.slab.unit p) (B i) (B j) =
      if i = j then 1 else 0) (T : Tensor (TangentSpace A p) m n) :
    h.metric.observerNorm (h.slab.unit p) T ^ 2 = ∑ i, (Tensor.components B m n T i) ^ 2 := by
  rw [IsLorentzian.observerNorm,Tensor.metricNorm_ortho hB,EuclideanSpace.real_norm_sq_eq]

theorem connection_scale {r : ℝ} (hr : 0 < r) :
    let G := h.metric.rescale hr
    SameConnection A ((r^2)⁻¹ • g) g ∧
    G.vectorDerivative = h.metric.vectorDerivative ∧
    G.mixed = h.metric.mixed ∧ G.jet 0 = (r^2)⁻¹ • h.metric.jet 0 ∧
    G.ricciJet 0 = h.metric.ricciJet 0 :=
  h.metric.connection_scaling (by positivity)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem spatialSize_top (s : J) (T : ∀ p : Leaf J t s, Tensor (TangentSpace S p) m n) :
    h.spatialSize s T ⊤ = essSup (fun p => ‖(h.level s).spatial.tensorNorm (T p)‖ₑ)
      (h.volume s) := by
  rw [spatialSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]

theorem ambientSize_top (s : J) (T : ∀ p : Leaf J t s, Tensor (TangentSpace A p.val) m n) :
    h.ambientSize s T ⊤ = essSup
      (fun p => ‖h.metric.observerNorm (h.slab.unit p.val) (T p)‖ₑ) (h.volume s) := by
  rw [ambientSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]

theorem spaceVolume_scale (c : ℝ) {r : ℝ} (hr : 0 < r) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).spaceVolume = ENNReal.ofReal ((r^4)⁻¹) • h.spaceVolume := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  rw [spaceVolume_eq,spaceVolume_eq]
  exact SpatialScaling.volume_scale_dim _ h.metric.toSmoothMetric hr

theorem curvatureIntegral_eq (s : J) :
    h.curvatureIntegral s = h.ambientSize s (h.curvature s) 2 ^ 2 := by
  let j := inclusion J t s
  let T := fun p : Leaf J t s => normal A g t p.val
  have H := h.metric.observerL2_sq (j := j) (T := T)
    (fun p : Leaf J t s => h.slab.unit p.val) (h.curvature s) (h.volume s)
  rw [h.metric.observerL2_eq_eLpNorm] at H
  refine Eq.trans ?_ H.symm
  exact lintegral_congr fun p => congrArg ENNReal.ofReal
    (h.metric.observerNorm_sq (h.slab.unit _) (h.curvature s p))

end Curvature.MaximalSlab
