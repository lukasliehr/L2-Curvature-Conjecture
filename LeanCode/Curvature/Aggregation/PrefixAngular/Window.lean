import Curvature.Aggregation.PrefixAngular.Buffer
import Curvature.Aggregation.PrefixData.Notation
import Curvature.Optical.Buffer.Original

/-!
# The window of the phase on the support of the cutoff

For `st:fd147-3:buffer`. On the buffer `[0,S] × B_{3R}` the uniform bound `|u|+|d_ωu| ≤ B` puts all
levels of `supp χ₀` in the interval `I_f = [-B,B]`, simultaneously in time and angle. In the angular
labels the part of a section over `supp χ₀` lies in the disk of radius `B`, and the area density is
at most four. So its area is at most `4πB²`, at the two caps too. Off `supp χ₀` the cutoff vanishes
on an open neighbourhood for all times and angles, so `b^v f_p` vanishes there with all its
derivatives.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open Metric (closedBall)
open NormalRecord (Multipliers)
open Optical
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Buffer (BufferInput BufferSlab PreparedBuffer outputCut)
open Optical.NormalData (Event Ψ minus)
open Optical.NormalizedPhase (AngularBasis label label_fst label_norm)
open PrefixData

/-! ### The area of a part of a section -/

section Area
variable {S Λ A M t : ℝ} {B : BufferSlab S Λ}

/-- The part of a section over a closed set with `|d_ωu| ≤ M` lies in a disk of radius `M` in the
angular labels, with area density at most `A²`. -/
theorem section_part (h : B.Charts A) (ht : t ∈ Icc 0 S) (θ : Sphere) (v : ℝ) {K : Set Space}
    (hK : IsClosed K) (hM : 0 ≤ M) (hu : ∀ x ∈ K, ‖angularD (fun ν => B.u (t,x,ν)) θ‖ ≤ M) :
    PhaseSlab.sectionArea B.phase t v θ K ≤ ENNReal.ofReal (A^2 * (M^2 * Real.pi)) := by
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  have hs : ∀ y, B.chart a (t,(v,y)) ∈ K → y ∈ closedBall 0 M := fun y hy => by
    have h₁ : Ψ B.u t θ (B.chart a (t,(v,y))) = label a (v,y) := h.right θ ht (label a (v,y))
    have h₂ : ‖(label a (v,y)).snd‖ ≤ M := h₁ ▸ hu _ hy
    have h₃ := (WithLp.prod_norm_sq_eq_of_L2 (label a (v,y))).symm.trans (label_norm a (v,y))
    rw [label_fst,Real.norm_eq_abs,sq_abs] at h₃
    have h₄ := add_left_cancel h₃
    rw [mem_closedBall_zero_iff]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₄).symm.trans_le h₂
  rw [← lintegral_indicator_one hK.measurableSet,
    h.lintegral_section a ht v (measurable_one.indicator hK.measurableSet)]
  calc _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (A^2) *
          (closedBall 0 M).indicator 1 y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : B.chart a (t,(v,y)) ∈ K
        · rw [indicator_of_mem hy,indicator_of_mem (hs y hy)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h.areaDensity_bounds a ht (v,y)).2.2) le_rfl
        · rw [indicator_of_notMem hy,mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (A^2) * (ENNReal.ofReal M ^ 2 * ENNReal.ofReal Real.pi) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
    _ = _ := by
        rw [← ENNReal.ofReal_pow hM,← ENNReal.ofReal_mul (sq_nonneg M),
          ← ENNReal.ofReal_mul (sq_nonneg A)]

end Area

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The constants -/

/-- The number `B = 1+3(r₂+√Λ_g)+C_seed+8` of the buffer proposition at `R_* = R`. -/
def window (C : DomainChoices p) : ℝ :=
  BufferSlab.phaseConst 2 C.buffer.par.Λ C.seed.C (3 * C.R)

/-- The bound `4πB²` of the area over the support of the cutoff. -/
def windowArea (C : DomainChoices p) : ℝ := 2^2 * (window C ^ 2 * Real.pi)

theorem one_le_window (C : DomainChoices p) : 1 ≤ window C := by
  have hΛ : 1 ≤ C.buffer.par.Λ := C.buffer.par.ellipticity
  have hR : 0 < C.R := C.ext.R_pos
  have h₁ : 0 ≤ √C.buffer.par.Λ := Real.sqrt_nonneg _
  have h₂ := C.seed.one_le_C
  have h₃ : 0 ≤ 2 * √C.buffer.par.Λ * (2 * √C.buffer.par.Λ * (3 * C.R) + 1) := by positivity
  unfold window BufferSlab.phaseConst BufferSlab.outerRadius BufferSlab.innerRadius
  linarith

theorem windowArea_pos (C : DomainChoices p) : 0 < windowArea C := by
  have h := one_le_window C
  unfold windowArea
  positivity

theorem support_cutoff (C : BaseChoices p) : tsupport C.χ₀ ⊆ closedBall 0 (2 * C.R) :=
  closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
    (le_of_not_ge fun h => hx (C.cutoffs_spec.2.2.2.2.1 x h))) Metric.isClosed_closedBall

section Datum
variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    {h : ℝ} (B : PreparedBuffer C.buffer X.S h X.record.q.η C.seed.C)

/-- `|u|+|d_ωu| ≤ B` on `[0,S] × supp χ₀`. -/
theorem buffer_bound {t : ℝ} (ht : t ∈ Icc 0 X.S) {x : Space} (hx : x ∈ tsupport C.χ₀)
    (θ : Sphere) : |B.u (t,x,θ)| ≤ window C ∧
      ‖angularD (fun ν => B.u (t,x,ν)) θ‖ ≤ window C := by
  have hR : 0 < C.R := C.ext.R_pos
  have hr := B.input.radii_order
  have h₁ : x ∈ closedBall (0:Space) (Buffer.radiusTwo 2 C.buffer.par.Λ C.R) := by
    refine Metric.closedBall_subset_closedBall ?_ (support_cutoff C.toBaseChoices hx)
    have h₂ : 3 * C.R + 2 ≤ Buffer.radiusOne 2 C.buffer.par.Λ C.R := hr.2.1
    have h₃ : Buffer.radiusOne 2 C.buffer.par.Λ C.R < Buffer.radiusTwo 2 C.buffer.par.Λ C.R - 1 :=
      hr.2.2.1
    linarith
  have h₄ := (le_add_of_nonneg_right (norm_nonneg _)).trans
    (B.input.phase_bound (p := (t,x)) ⟨ht,h₁⟩ θ)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₄,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h₄⟩

/-- The area over the support of `χ₀` on every section, both cap times included. -/
theorem buffer_area {t : ℝ} (ht : t ∈ Icc 0 X.S) (θ : Sphere) (v : ℝ) :
    PhaseSlab.sectionArea B.phase t v θ (tsupport C.χ₀) ≤ ENNReal.ofReal (windowArea C) :=
  section_part B.charts ht θ v (isClosed_tsupport _) (zero_le_one.trans (one_le_window C))
    fun _ hx => (buffer_bound B ht hx θ).2

end Datum

/-! ### The weights off the window -/

section Weights
variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- Off the support of the cutoff `b^v f_p` vanishes on a spatial neighbourhood, for all times and
all angles. -/
theorem weight_far {x : Space} (hx : x ∉ tsupport C.χ₀) (r : ℕ) (w : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ (t : ℝ) (θ : Sphere), X.phase.b (t,y) θ ^ w * X.f r (t,y) θ = 0 := by
  filter_upwards [(isClosed_tsupport C.χ₀).isOpen_compl.mem_nhds hx] with y hy t θ
  rw [Base.f,image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul,mul_zero]

/-- Off the support of the cutoff the spacetime differential on the slab and the angular
differential of `b^v f_p` vanish. -/
theorem weight_differential {q : Event} (hq : q.2 ∉ tsupport C.χ₀) (r : ℕ) (w : ℝ) (θ : Sphere) :
    X.phase.b q θ ^ w * X.f r q θ = 0 ∧
      fderiv ℝ (fun q => X.phase.b q θ ^ w * X.f r q θ) q = 0 ∧
      diff (E := Space) (Time.Domain.closedInterval X.T.pos)
        (fun q => X.phase.b q θ ^ w * X.f r q θ) q = 0 ∧
      angularD (fun ν => X.phase.b q ν ^ w * X.f r q ν) θ = 0 := by
  have h := weight_far X hq r w
  have h₀ (θ : Sphere) : X.phase.b q θ ^ w * X.f r q θ = 0 := h.self_of_nhds q.1 θ
  have h₁ : (fun q => X.phase.b q θ ^ w * X.f r q θ) =ᶠ[𝓝 q] fun _ => 0 := by
    have h₂ := (continuous_snd (X := ℝ) (Y := Space)).tendsto q |>.eventually h
    filter_upwards [h₂] with y hy using hy y.1 θ
  refine ⟨h₀ θ,?_,?_,?_⟩
  · rw [h₁.fderiv_eq]
    exact fderiv_const_apply 0
  · rw [Strategy.Provisional.slab_diff,
      (h₁.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h₁.self_of_nhds]
    exact fderivWithin_const_apply 0
  · rw [show (fun ν => X.phase.b q ν ^ w * X.f r q ν) = fun _ => 0 from funext h₀]
    ext v
    obtain ⟨z,rfl⟩ := (Angular.identifyPlane θ).surjective v
    rw [Dispersive.angularD_apply]
    exact DFunLike.congr_fun mfderiv_const z

end Weights
end Curvature.Aggregation.PrefixAngular
