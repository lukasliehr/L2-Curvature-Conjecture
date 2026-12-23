import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.MassiveShear.Comparison.Inner
import Curvature.Optical.MassiveShear.Comparison.Volume

/-!
# Components in the spatial frame and the volume norms

For Theorem `st:a19-shear-sector:comparison`. The components in the angle-independent frame of the
buffer are linear in the tensor, and their Euclidean norm is the spatial Hilbert norm. Extended by
zero to all times they are Borel functions. On the support of the cutoff `|u| ≤ B`, so the volume
norms of a field supported there are at most `(2BA)^{1/q}` times its norms on the faces.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open AngularGeometry (turn angular_chart)
open Buffer (BufferSlab SliceFrame Step)
open PhaseSlab (face slabVolume)
open Sharp (X)

/-- The closed slab in the global coordinates. -/
def closedSlab (S : ℝ) : Set (ℝ × Space) := Icc 0 S ×ˢ univ

theorem closedSlab_measurable {S : ℝ} : MeasurableSet (closedSlab S) :=
  measurableSet_Icc.prod .univ

/-- The extension by zero of a function continuous on the closed slab is Borel. -/
theorem slab_measurable_indicator {S : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {f : ℝ × Space → E} (hf : ContinuousOn f (closedSlab S)) :
    Measurable ((closedSlab S).indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const closedSlab_measurable

/-- The angular derivatives of a field over the patches are continuous on the closed slab. -/
theorem PatchReg.angular_continuousOn {S : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ × Space → Sphere → F} (hT : PatchReg S T) (hS : 0 < S) (θ : Sphere)
    (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ContinuousOn (fun p => AngularGeometry.angular X (T p) θ ν) (closedSlab S) := by
  have hψ : chartAt X θ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere := chart_mem_maximalAtlas θ
  have hθ : θ ∈ (chartAt X θ).source := mem_chart_source X θ
  have h := Differentiation.Reg.spatialRegular fun n => hT.chart hS hψ n
  let ι : ℝ × Space → ℝ × Space × X := fun p => (p.1,p.2,chartAt X θ θ)
  have hι : Continuous ι := by fun_prop
  have hm : MapsTo ι (closedSlab S)
      (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ (chartAt X θ).target)) :=
    fun p hp => ⟨hp.1,mem_univ _,(chartAt X θ).map_source hθ⟩
  have hd := (h.continuous_deriv le_top).comp hι.continuousOn hm
  refine (hd.clm_apply (continuousOn_const (c := ((0 : Space),turn (chartAt X θ) θ ν)))).congr
    fun p hp => ?_
  have h₁ := h.hasFDerivAt le_top (ι p) (hm hp)
  have h₂ : HasFDerivAt (fun y : X => ((p.2,y) : Space × X))
      (ContinuousLinearMap.inr ℝ Space X) (chartAt X θ θ) := hasFDerivAt_prodMk_right p.2 _
  have h₃ := h₁.comp (chartAt X θ θ) h₂
  exact angular_chart hψ isOpen_univ ⟨hθ,mem_univ θ⟩ h₃
    (fun θ' hθ' => congrArg (T p) ((chartAt X θ).left_inv hθ'.1).symm) ν

section Frame

variable {S : ℝ} {G : Geometry S} (F : SliceFrame G.slab) {r : ℕ}

/-- The components of a tensor in the spatial frame of the buffer. -/
def componentMap (p : ℝ × Space) :
    ((ℝ × Space) [×r]→L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r → Fin 3) :=
  (EuclideanSpace.equiv (Fin r → Fin 3) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × Space) ℝ fun i => ((0:ℝ),F.E (a i) p)

theorem componentMap_norm (p : ℝ × Space) (T : (ℝ × Space) [×r]→L[ℝ] ℝ) :
    ‖componentMap F p T‖ = spatialLength F p T := rfl

/-- The components of a continuous tensor are continuous on the closed slab. -/
theorem componentMap_continuousOn {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : ContinuousOn T (closedSlab S)) :
    ContinuousOn (fun p => componentMap F p (T p)) (closedSlab S) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun a => ?_)
  exact hT.eval (continuousOn_pi.mpr fun i =>
    (Buffer.vector_contDiff (F.smooth (a i))).continuousOn)

end Frame

namespace Localized

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step}
    {S h η Λ A I₀ C R Cₑ : ℝ} (L : Localized T prof φ S h η Λ A I₀ C R Cₑ) (θ : Sphere)

set_option synthInstance.maxSize 2048 in
set_option maxSynthPendingDepth 3 in
/-- The phase is at most `B` on the support of the cutoff. -/
theorem phase_le {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (hx : ‖p.2‖ ≤ 2*R) :
    |L.phase.u (p.1,p.2,θ)| ≤ BufferSlab.phaseConst A Λ I₀ (3*R) := by
  have h₀ := L.buffer.radii_order
  have hR := L.R_pos
  have h := L.buffer.phase_bound (p := p)
    ⟨hp,mem_closedBall_zero_iff.mpr (by linarith [h₀.2.1,h₀.2.2.1])⟩ θ
  have h₁ := norm_nonneg (Dispersive.angularD (fun ν => L.buffer.u (p.1,p.2,ν)) θ)
  have h₂ := norm_nonneg (PhaseSlab.roundH (fun ν => L.buffer.u (p.1,p.2,ν)) θ)
  have h₃ : |L.buffer.u (p.1,p.2,θ)| ≤ BufferSlab.phaseConst A Λ I₀ (3*R) := by linarith
  exact h₃

/-- The factor `(2BA)^{1/q}` from the faces to the volume, not smaller than one. -/
def volumeCost (A B : ℝ) (q : ℝ≥0∞) : ℝ := max 1 (2*B*A) ^ (1/q.toReal)

theorem volumeCost_one (A B : ℝ) (q : ℝ≥0∞) : 1 ≤ volumeCost A B q :=
  Real.one_le_rpow (le_max_left _ _) (one_div_nonneg.mpr ENNReal.toReal_nonneg)

/-- The volume norm of a Borel function supported in the buffer from its norms on the faces. -/
theorem volume_norm {f : ℝ × Space → ℝ} (hf : Measurable f)
    (hs : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → 2*R ≤ ‖p.2‖ → f p = 0) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq' : q ≠ ⊤) {c : ℝ} (hN : ∀ v, eLpNorm f q (face L.phase v θ) ≤ ENNReal.ofReal c) :
    eLpNorm f q (slabVolume L.slab) ≤
      ENNReal.ofReal (volumeCost A (BufferSlab.phaseConst A Λ I₀ (3*R)) q * c) := by
  have h := Comparison.volume_le (A := A) (B := BufferSlab.phaseConst A Λ I₀ (3*R)) (q := q)
    L.buffer.toBufferSlab (θ := θ) (fun t ht x => (L.charts.b_mem t ht x θ).2) hf
    (fun p hp hn => L.phase_le θ hp (le_of_lt (not_le.mp fun hx => hn (hs p hp hx)))) hq hq' hN
  refine h.trans ?_
  rw [volumeCost,ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _),
    ← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (le_max_left _ _))
      (one_div_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    (one_div_nonneg.mpr ENNReal.toReal_nonneg)) _

/-- The volume norms from the components extended by zero. -/
theorem bulk_components {I : Set ℝ} {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ)
    (q : ℝ≥0∞) : L.bulk I q F ≤ eLpNorm ((closedSlab S).indicator fun p =>
      componentMap L.frame p (F p)) q (slabVolume L.slab) := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_mono_enorm_ae ?_)
  filter_upwards [PhaseSlab.slabVolume_carrier (D := L.slab)] with p hp
  rw [indicator_of_mem (show p ∈ closedSlab S from ⟨hp,mem_univ _⟩)]
  have h : ‖spatialLength L.frame p (F p)‖ₑ ≤ ‖componentMap L.frame p (F p)‖ₑ :=
    enorm_le_iff_norm_le.mpr (Real.norm_of_nonneg (AngularGeometry.frameLength_nonneg _ _)).le
  exact (enorm_enorm _).trans_le h

end Localized

end Curvature.Optical.MassiveShear
