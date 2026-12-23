import Curvature.Optical.Buffer.Face
import Curvature.Optical.PhaseSlab.Signed

/-!
# The optical chart of a face and its measures

For `st:fd093-1:face-chart`. The chart `(t,y) ↦ (t,X_t(y))` is a smooth diffeomorphism onto the
face with time vector `nL`, and `dA_t = J_t dy` with `A⁻² ≤ J_t ≤ A²` for the chart constant A of
the buffer. In cap parameters it is the ray diffeomorphism of the phase setting. On the open time
interior the signed fields of `U = -u` are the fields of the slab.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer.Face

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst)
open Sharp (X time slab)

variable (f : Face) {S Λ A : ℝ} {B : BufferSlab S Λ} (h : B.Charts A) {t : ℝ}
include h

theorem point_mem (ht : t ∈ Icc 0 S) (y : X) : f.point B (t,y) ∈ f.cut B t :=
  h.u_chart f.a ht (f.v,y)

theorem labels_point (ht : t ∈ Icc 0 S) (y : X) : f.labels B (t,f.point B (t,y)) = y := by
  change ((label f.a).symm (Ψ B.u t f.θ (B.X f.θ (t,label f.a (f.v,y))))).2 = y
  rw [h.right f.θ ht,ContinuousLinearEquiv.symm_apply_apply]

theorem point_labels (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ f.cut B t) :
    f.point B (t,f.labels B (t,x)) = x := by
  have h1 : (f.v,f.labels B (t,x)) = (label f.a).symm (Ψ B.u t f.θ x) := by
    refine Prod.ext ?_ rfl
    have h2 := label_fst f.a ((label f.a).symm (Ψ B.u t f.θ x))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    exact (Eq.symm hx).trans h2
  change B.X f.θ (t,label f.a (f.v,f.labels B (t,x))) = x
  rw [h1,ContinuousLinearEquiv.apply_symm_apply,h.left f.θ ht]

theorem point_contDiffOn : ContDiffOn ℝ ∞ (f.point B) (Icc 0 S ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (B.chart f.a) (Icc 0 S ×ˢ univ) :=
    fun z hz => (h.chart_smooth f.a z hz).regular hz
  exact h1.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    fun z hz => ⟨hz.1,mem_univ _⟩

theorem labels_contDiffOn : ContDiffOn ℝ ∞ (f.labels B) (Icc 0 S ×ˢ univ) := by
  let ℓ : PhaseSpace f.θ →L[ℝ] X :=
    (ContinuousLinearMap.snd ℝ ℝ X).comp (label f.a).symm.toContinuousLinearMap
  exact ℓ.contDiff.comp_contDiffOn (h.optical_contDiffOn f.θ)

/-- The time vector of the optical chart is `nL`. -/
theorem chart_deriv (ht : t ∈ Icc 0 S) (y : X) : HasDerivWithinAt (fun s => f.chart B (s,y))
    (B.slab.n (f.chart B (t,y)) • B.phase.L (f.chart B (t,y)) f.θ) (Icc 0 S) t :=
  (h.optical_rays f.θ).2.2.2.2 t ht (label f.a (f.v,y))

/-- The optical chart is a smooth diffeomorphism of `[0,S] × ℝ²` onto the face. Its inverse is
`(t,x) ↦ (t,d_ωu(t,x,ω))` and its time vector is `nL`. -/
theorem chart_diffeo :
    ContDiffOn ℝ ∞ (f.chart B) (Icc 0 S ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p => (p.1,f.labels B p)) (Icc 0 S ×ˢ univ) ∧
    MapsTo (f.chart B) (Icc 0 S ×ˢ univ) (f.sheet B) ∧
    (∀ z ∈ Icc 0 S ×ˢ (univ : Set X), ((f.chart B z).1,f.labels B (f.chart B z)) = z) ∧
    (∀ p ∈ f.sheet B, f.chart B (p.1,f.labels B p) = p) ∧
    ∀ t ∈ Icc 0 S, ∀ y, HasDerivWithinAt (fun s => f.chart B (s,y))
      (B.slab.n (f.chart B (t,y)) • B.phase.L (f.chart B (t,y)) f.θ) (Icc 0 S) t :=
  ⟨contDiffOn_fst.prodMk (f.point_contDiffOn h),contDiffOn_fst.prodMk (f.labels_contDiffOn h),
    fun z hz => ⟨hz.1,f.point_mem h hz.1 z.2⟩,
    fun z hz => Prod.ext rfl (f.labels_point h hz.1 z.2),
    fun _ hp => Prod.ext rfl (f.point_labels h hp.1 hp.2),fun _ ht y => f.chart_deriv h ht y⟩

/-- In cap parameters the chart is the ray diffeomorphism of the phase setting. -/
theorem chart_rays {x₀ : Space} (hx : x₀ ∈ f.cut B 0) (t : ℝ) :
    f.point B (t,f.labels B (0,x₀)) = (h.rays f.θ f.v).flow (t,x₀) := by
  have h1 : (f.v,f.labels B (0,x₀)) = (label f.a).symm (Ψ B.u 0 f.θ x₀) := by
    refine Prod.ext ?_ rfl
    have h2 := label_fst f.a ((label f.a).symm (Ψ B.u 0 f.θ x₀))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    exact (Eq.symm hx).trans h2
  change B.X f.θ (t,label f.a (f.v,f.labels B (0,x₀))) = B.X f.θ (t,Ψ B.u 0 f.θ x₀)
  rw [h1,ContinuousLinearEquiv.apply_symm_apply]

/-! ### Area densities -/

theorem density_bounds (ht : t ∈ Icc 0 S) (y : X) :
    (A^2)⁻¹ ≤ f.density B (t,y) ∧ f.density B (t,y) ≤ A^2 :=
  (h.areaDensity_bounds f.a ht (f.v,y)).2

/-- `dA_t = J_t(y) dy` in the optical chart. -/
theorem area_chart (ht : t ∈ Icc 0 S) : f.area B t =
    ((volume : Measure X).withDensity fun y => ENNReal.ofReal (f.density B (t,y))).map
      fun y => f.point B (t,y) := h.section_area f.a ht f.v

/-- `dt dA_t = J_t(y) dt dy` in the optical chart. -/
theorem measure_chart : f.measure B =
    ((slab S).withDensity fun z => ENNReal.ofReal (f.density B z)).map (f.chart B) :=
  h.face_measure f.a f.v

theorem lintegral_area (ht : t ∈ Icc 0 S) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂f.area B t = ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) * g (f.point B (t,y)) :=
  h.lintegral_section f.a ht f.v hg

theorem lintegral_measure {g : ℝ × Space → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂f.measure B = ∫⁻ t in Icc 0 S, ∫⁻ y,
      ENNReal.ofReal (f.density B (t,y)) * g (f.chart B (t,y)) :=
  h.lintegral_face f.a f.v hg

end Curvature.Optical.Buffer.Face
