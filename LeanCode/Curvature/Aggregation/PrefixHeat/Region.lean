import Curvature.Aggregation.PrefixHeat.Exterior
import Curvature.Aggregation.PrefixHeat.NormalSlope
import Curvature.Aggregation.PrefixHeat.Transfer

/-!
# First derivatives of the metric and of the normal for `R ≤ |x|`

For Lemma `st:fd147-3:cut-heat`, step 2, item (4) of the face input. In the exterior region the
exterior lemma bounds the first derivatives of `g_t` and of `b` and the first two spatial
derivatives of the phase in the normal labels. Hence `|∂_xg_t| + |∇N|` is bounded for `R ≤ |x|` with
a constant which depends only on fields (1)–(3).
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Frobenius Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open FIO.Face (covector_norm_le form_norm_le lapse_smooth slopeLength slopeLength_eq)
open Initial.Annulus (Parameters)
open Mixed (derivs derivs_step derivs_zero unitIndex)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (BufferSlab OrdinaryLength coefMatrix form_le_matrix ordinaryLength)
open Optical.Lapse.FixedExterior
open Optical.NormalData (Event Sign minus)
open Optical.PhaseSlab (planeBasis)
open Slab (side)
open Sobolev (MultiIndex axis)
open Strategy.Provisional

namespace PrefixHeat

private theorem one_sum (i : Fin 3) : ∑ k, (0 + unitIndex i : MultiIndex 3) k = 1 := by
  fin_cases i <;> rfl

private theorem two_sum (i j : Fin 3) :
    ∑ k, (0 + unitIndex j + unitIndex i : MultiIndex 3) k = 2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- A first derivative in the notation of multi-indices. -/
theorem derivs_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Space → V}
    (hf : ContDiff ℝ ∞ f) (x : Space) (i : Fin 3) :
    derivs axis (0 + unitIndex i) f x = fderiv ℝ f x (axis i) := by
  rw [derivs_step axis hf.contDiffOn isOpen_univ 0 i (mem_univ x),derivs_zero]

/-- A second derivative in the notation of multi-indices. -/
theorem derivs_two {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) (i j : Fin 3) :
    derivs axis (0 + unitIndex j + unitIndex i) f x =
      fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  rw [derivs_step axis hf.contDiffOn isOpen_univ _ i (mem_univ x),
    show derivs axis (0 + unitIndex j) f = fun y => fderiv ℝ f y (axis j) from
      funext fun y => derivs_one hf y j]
  have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (axis j) x)
  rw [h.fderiv]
  simp

section Point
variable {S Λ : ℝ} {B : BufferSlab S Λ} {R₀ η K : ℝ} {E : ℤ → ℝ}
    (h : PhaseExterior B.phase R₀ η K E) (hK : 1 ≤ K) (hη : η ∈ Icc (0:ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ outside R₀)
include h ht hx

/-- The metric and its first derivatives in the exterior region. -/
theorem metric_jets : ‖B.slab.slice (t,x)‖ ≤ K ∧
    slopeLength (fun y => B.slab.slice (t,y)) x ≤ 2 * K := by
  have h₀ := (h.metric_le t ht 0 (by simp) x hx).1
  rw [derivs_zero] at h₀
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans h₀
  have hg : ContDiff ℝ ∞ fun y => B.slab.slice (t,y) := B.slice_smooth.spatial ht
  have hm : ContDiff ℝ ∞ fun y => coefMatrix (B.slab.slice (t,y)) :=
    (LinearMap.toContinuousLinearMap Buffer.coefLinear).contDiff.comp hg
  refine ⟨(form_le_matrix _).trans h₀,?_⟩
  rw [slopeLength_eq (hg.differentiable (by simp) x),Buffer.cartesianPartials_one]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ K ^ 2)).trans ?_
  · have h₁ := (h.metric_le t ht (0 + unitIndex i) (by rw [one_sum]; norm_num) x hx).1
    rw [derivs_one hm x i] at h₁
    exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg K]

/-- The null lapse and its first derivatives in the exterior region. -/
theorem lapse_jets (θ : Sphere) : |B.phase.b (t,x) θ| ≤ K ∧
    ‖fderiv ℝ (fun y => B.phase.b (t,y) θ) x‖ ≤ 2 * K := by
  have h₀ := (h.lapse_space t ht 0 (by simp) x hx θ).1
  rw [derivs_zero] at h₀
  have hb : ContDiff ℝ ∞ fun y => B.phase.b (t,y) θ :=
    (Buffer.function_contDiff (lapse_smooth (B := B) (θ := θ))).comp_contDiff
      (contDiff_const.prodMk contDiff_id) fun y => ⟨ht,mem_univ y⟩
  refine ⟨h₀,covector_norm_le ((abs_nonneg _).trans h₀) fun i => ?_⟩
  have h₁ := (h.lapse_space t ht (0 + unitIndex i) (by rw [one_sum]; norm_num) x hx θ).1
  rwa [derivs_one hb x i] at h₁

include hK hη

/-- The first two spatial derivatives of the phase in the exterior region. -/
theorem phase_jets (hR : 2 ≤ R₀) (θ : Sphere) : ‖phaseSlope B θ t x‖ ≤ 2 * (1 + K ^ 2) ∧
    ‖fderiv ℝ (phaseSlope B θ t) x‖ ≤ 4 * K ^ 2 := by
  have hu : ContDiff ℝ ∞ fun y => B.phase.u (t,y,θ) :=
    contMDiff_iff_contDiff.mp (PhaseSlab.slice_smooth B.phase (mem_univ θ) ht)
  have hl : ContDiff ℝ ∞ fun y : Space => ⟪y,(θ : Space)⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have hρ : ContDiff ℝ ∞ fun y => remainderField B.phase t (y,θ) :=
    (hu.sub contDiff_const).sub hl
  obtain ⟨j,hj⟩ := shell_exists (outside_pos (one_le_two.trans hR) hx)
  have h2 : (1:ℝ) ≤ (2:ℝ)^j := by
    have := shell_radius hx hj
    linarith
  have hE₀ := h.envelope.nonneg j (shell_radius hx hj)
  have hE : E j ≤ K := (h.envelope.le (mul_nonneg (zero_le_one.trans hK) hη.1)
    (shell_radius hx hj)).trans (mul_le_of_le_one_right (zero_le_one.trans hK) hη.2)
  have hs (γ : MultiIndex 3) (hγ : ∑ i, γ i ≤ 5) :
      ‖derivs axis γ (fun y => remainderField B.phase t (y,θ)) x‖ ≤ K ^ 2 := by
    have h₁ := h.phase_le t ht γ 0 hγ (by norm_num) (by omega) j x hx hj θ (planeBasis θ)
    rw [length_spatial (outside_open _) (PhaseExterior.end_smooth B.phase ht).1 hx] at h₁
    refine h₁.trans ?_
    have h₃ : ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h2 (by
        have : (0:ℝ) ≤ (∑ i, γ i : ℕ) := Nat.cast_nonneg _
        linarith)
    rw [sq]
    exact mul_le_mul (mul_le_of_le_one_right (zero_le_one.trans hK) h₃) hE hE₀
      (zero_le_one.trans hK)
  have hf (y : Space) : fderiv ℝ (fun y => remainderField B.phase t (y,θ)) y =
      phaseSlope B θ t y - innerSL ℝ (θ : Space) := by
    have e₁ := (((hu.differentiable (by simp) y).hasFDerivAt.sub_const t).sub
      ((innerSL ℝ (θ : Space)).hasFDerivAt (x := y)))
    refine Eq.trans (congrArg (fun f => fderiv ℝ f y) (funext fun z => ?_)) e₁.fderiv
    change _ - _ - _ = _ - _ - inner ℝ (θ : Space) z
    rw [real_inner_comm]
  constructor
  · refine covector_norm_le (by positivity) fun i => ?_
    have h₁ := hs (0 + unitIndex i) (by rw [one_sum]; norm_num)
    rw [derivs_one hρ x i,hf x,sub_apply] at h₁
    have h₃ : |innerSL ℝ (θ : Space) (axis i)| ≤ 1 := by
      change |⟪(θ : Space),axis i⟫_ℝ| ≤ 1
      refine (abs_real_inner_le_norm _ _).trans ?_
      have e₁ : ‖(axis i : Space)‖ = 1 := by simp [Sobolev.axis]
      have e₂ : ‖(θ : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      rw [e₁,e₂,mul_one]
    have h₄ := abs_add_le (phaseSlope B θ t x (axis i) - innerSL ℝ (θ : Space) (axis i))
      (innerSL ℝ (θ : Space) (axis i))
    rw [sub_add_cancel] at h₄
    rw [Real.norm_eq_abs] at h₁
    linarith
  · refine form_norm_le (by positivity) fun i j => ?_
    have h₁ := hs (0 + unitIndex j + unitIndex i) (by rw [two_sum]; norm_num)
    rw [derivs_two hρ x i j,show fderiv ℝ (fun y => remainderField B.phase t (y,θ)) =
      fun y => phaseSlope B θ t y - innerSL ℝ (θ : Space) from funext hf,
        fderiv_sub_const] at h₁
    exact h₁

end Point

/-- The constant of the region `R ≤ |x|` for the metric comparison `Λ` and the exterior constant. -/
def regionCost (Λ K : ℝ) : ℝ := 2 * K + 3 * ((K * (3/2 * Λ * (2 * K) * √Λ) + 2 * K * √Λ +
  (2 * K * (2 * (1 + K ^ 2)) + K * (4 * K ^ 2))) * (√Λ * √Λ))

end PrefixHeat

namespace PrefixData

open PrefixHeat (lapse_jets metric_jets normal_slope_le phase_jets regionCost)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Item (4)** of the face input. The first coordinate derivatives of the metric and the slice
derivative of the normal are bounded for `R ≤ |x|` by a constant which precedes the multipliers, the
product and the size. -/
theorem exists_region_bound (C : BaseChoices p) : ∃ Kr : ℝ, 1 ≤ Kr ∧
    ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε), X.record.q.η ≤ min 1 C.ηext →
      ∀ t ∈ Icc 0 X.S, ∀ x : Space, C.R ≤ ‖x‖ → ∀ θ : Sphere,
        metricSlope X.T.slab (t,x) + ordinaryLength X.phase θ .gradN (t,x) ≤ Kr := by
  obtain ⟨K,h1,-,hK⟩ := exists_exterior_constant.{u} C
  refine ⟨max 1 (regionCost 2 K),le_max_left _ _,fun {μ ε} X hη t ht x hx θ => ?_⟩
  obtain ⟨E,hE⟩ := hK K le_rfl X hη
  have h : PhaseExterior (X.uniform.buffer minus).phase C.R₀ X.record.q.η K E :=
    hE X.phase fun θ q _ => congrFun X.phase_function (q.1,q.2,θ)
  have hη₀ : 0 ≤ X.record.q.η := (X.record.q.sizes X.record.unit).η_mem.1.le
  have hR : 16 ≤ C.R₀ := C.radii.1.1.trans C.radii.1.2
  have hx' : x ∈ outside C.R₀ := by
    have h₁ := C.radii.2.2.1.1
    have h₂ := C.radii.2.2.1.2.1
    change C.R₀ < ‖x‖
    linarith
  obtain ⟨g₀,g₁⟩ := metric_jets h ht hx'
  obtain ⟨b₀,b₁⟩ := lapse_jets h ht hx' θ
  obtain ⟨u₀,u₁⟩ := phase_jets h h1 ⟨hη₀,hη.trans (min_le_left _ _)⟩ ht hx' (by linarith) θ
  exact (add_le_add g₁ (normal_slope_le (X.uniform.buffer minus) θ ht x g₀ g₁ b₀ b₁ u₀ u₁)).trans
    (le_max_right _ _)

end PrefixData

end Curvature.Aggregation
