import Curvature.Optical.FixedFace.Broad.Slab

/-!
# The transported charts of both branches

`st:fm114-1:broad-inputs`, item (ii). For each branch, angle and round orthonormal identification
of the covectors with ℝ² the inverse maps `Φ_t = Ψ_t⁻¹ = F_t ∘ Ψ_0⁻¹` give the charts of the
fixed face data with comparison constant 2, hence with K since `2 ≤ 9 K_ch⁶ ≤ K`.
-/

open Filter MeasureTheory Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.FixedFace

open Angular (Sphere Space)
open Bel (ChartPoint ChartSpace)
open Heat.Plane (X)
open NormalData (Event Family Sign Ψ)
open NormalizedPhase (AngularBasis Product cut cut_labels cut_smooth cut_value cut_velocity label
  labels_cut)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ}

section Angle

variable (B : Lapse.Data S Λ η) (U : Family) (θ : Sphere) (z : ChartPoint)

/-- The phase at a fixed angle. -/
def angle (z : ChartPoint) : ℝ := U (z.1,z.2,θ)

theorem grad_angle : (product B).grad U z θ = grad B (angle U θ) z := by
  rw [Product.grad,Product.slope,product_h]
  rfl

theorem length_product (v : ChartSpace) : (product B).length z v = length B z v := by
  rw [Product.length,product_h]
  rfl

theorem b_angle : (product B).b U z θ = b B (angle U θ) z := by
  rw [Product.b,grad_angle,length_product]
  rfl

theorem V_angle : (product B).V U z θ = V B (angle U θ) z := by
  rw [Product.V,b_angle,grad_angle]
  rfl

theorem L_angle : (product B).L U z θ = L B (angle U θ) z := by
  rw [Product.L,V_angle]
  rfl

variable {B U z} (h : NormalizedPhase.Phase (product B) U)

include h

theorem angle_smooth : Bel.ChartSmooth (Lapse.slab S) (angle U θ) := fun z hz => by
  obtain ⟨D,g,ho,hzD,hg,he⟩ := Slab.germ_iff.mp ((h.smooth_angles univ).fixed (mem_univ θ) z hz)
  exact ⟨g,D,ho,hzD,hg,he⟩

theorem TU_angle (hz : z ∈ Lapse.slab S) : (product B).TU U z θ = B.dT (angle U θ) z := by
  rw [h.TU_eq hz θ]
  rfl

end Angle

section Diffeo

variable {θ : Sphere} (a : AngularBasis θ) {I : Set ℝ} {U : Family}
  {Θ : ℝ × PhaseSpace θ → Space} (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ) {t : ℝ}

/-- The label coordinates of a slice as a diffeomorphism. -/
def cutDiffeo (ht : t ∈ I) : (ℝ × X) ≃ₘ^∞⟮𝓘(ℝ,ℝ × X),𝓘(ℝ,ChartSpace)⟯ ChartSpace where
  toFun z := cut Θ a (t,z)
  invFun x := (label a).symm (Ψ U t θ x)
  left_inv := labels_cut a hΘ ht
  right_inv := cut_labels a hΘ ht
  contMDiff_toFun := ((cut_smooth a hΘ).spatial ht).contMDiff
  contMDiff_invFun := ((label a).symm.contDiff.comp (hΘ.smooth.spatial ht)).contMDiff

end Diffeo

/-- The charts of the fixed face data from a normalized phase with comparison constant 2. -/
def phaseCharts (B : Lapse.Data S Λ η) {U : Family} (h : NormalizedPhase.Phase (product B) U)
    {θ : Sphere} (a : AngularBasis θ) (small : η ≤ Lapse.provisionalThreshold Λ) (hK : 2 ≤ K)
    {Θ : ℝ × PhaseSpace θ → Space}
    (hΘ : SliceDiffeo (Icc 0 S) (fun p : Event => Ψ U p.1 θ p.2) Θ)
    (hc : ∀ t ∈ Icc 0 S, ∀ w u : ℝ × X,
      (2:ℝ)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ (product B).h (t,cut Θ a (t,w))
        (fderiv ℝ (fun z => cut Θ a (t,z)) w u) (fderiv ℝ (fun z => cut Θ a (t,z)) w u) ∧
      (product B).h (t,cut Θ a (t,w)) (fderiv ℝ (fun z => cut Θ a (t,z)) w u)
        (fderiv ℝ (fun z => cut Θ a (t,z)) w u) ≤ 2 * (u.1^2 + ‖u.2‖^2)) : Charts B K where
  small := small
  U := angle U θ
  smooth := angle_smooth θ h
  optical z hz := by
    rw [← TU_angle θ h hz,h.equation z hz θ,grad_angle,length_product]
  negative z hz := by
    rw [← TU_angle θ h hz]
    exact h.negative z hz θ
  one_le := one_le_two.trans hK
  Φ t := cutDiffeo a hΘ (projIcc 0 S B.time.1.le t).2
  level t ht w := by
    rw [projIcc_of_mem B.time.1.le ht]
    exact cut_value a hΘ ht w
  velocity t ht w := by
    have hv := (hasDerivWithinAt_id t (Icc 0 S)).prodMk (cut_velocity a hΘ h ht w)
    have he (r : ℝ) (hr : r ∈ Icc 0 S) : ((r,cutDiffeo a hΘ (projIcc 0 S B.time.1.le r).2 w) :
        ChartPoint) = (r,cut Θ a (r,w)) := by
      rw [projIcc_of_mem B.time.1.le hr]
      rfl
    have hg := NormalizedPhase.Phase.generator_velocity (P := product B) (U := U) θ
      (p := (t,cut Θ a (t,w))) ⟨ht,mem_univ _⟩
    rw [he t ht,← L_angle]
    exact (hv.congr he (he t ht)).congr_deriv hg
  comparable t ht w u := by
    have he : ⇑(cutDiffeo a hΘ (projIcc 0 S B.time.1.le t).2) = fun z => cut Θ a (t,z) := by
      rw [projIcc_of_mem B.time.1.le ht]
      rfl
    have hu : 0 ≤ u.1^2 + ‖u.2‖^2 := by positivity
    have hb := hc t ht w u
    rw [product_h] at hb
    rw [he]
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ two_pos hK) hu).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right hK hu)⟩

theorem phaseCharts_apply (B : Lapse.Data S Λ η) {U : Family}
    (h : NormalizedPhase.Phase (product B) U) {θ : Sphere} (a : AngularBasis θ)
    (small : η ≤ Lapse.provisionalThreshold Λ) (hK : 2 ≤ K) {Θ : ℝ × PhaseSpace θ → Space}
    (hΘ : SliceDiffeo (Icc 0 S) (fun p : Event => Ψ U p.1 θ p.2) Θ) (hc) {t : ℝ}
    (ht : t ∈ Icc 0 S) (w : ℝ × X) :
    (phaseCharts B h a small hK hΘ hc).Φ t w = cut Θ a (t,w) := by
  change cutDiffeo a hΘ (projIcc 0 S B.time.1.le t).2 w = _
  rw [projIcc_of_mem B.time.1.le ht]
  rfl

namespace SlabInputs

open NormalizedPhase.Interval (incl)

variable {K Λ s h η : ℝ} (I : SlabInputs K Λ s h η) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)

/-- The inverse slice maps of the ray theorem, with the null charts of all levels and the comparison
of the leaf charts. -/
theorem exists_cut : ∃ Θ : ℝ × PhaseSpace θ → Space,
    SliceDiffeo (Icc 0 s) (fun p : Event => Ψ (I.U σ) p.1 θ p.2) Θ ∧
      (∀ z : ℝ, ∃ N : ShortNull.Slab NormalizedPhase.Interval.model I.P.field I.P.clock 0 s 2,
        N.carrier = {q | I.P.clock q ∈ Icc 0 s ∧ I.U σ (I.P.clock q,q.2,θ) = z} ∧
        (∀ q, N.L q = (I.phase σ).family.L q θ) ∧
        ∀ p ∈ ShortNull.Strip 0 s, incl (N.Ψ p) = (p.1,cut Θ a (p.1,(z,p.2)))) ∧
      ∀ t ∈ Icc 0 s, ∀ w u : ℝ × X,
        (2:ℝ)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ I.P.h (t,cut Θ a (t,w))
          (fderiv ℝ (fun z => cut Θ a (t,z)) w u) (fderiv ℝ (fun z => cut Θ a (t,z)) w u) ∧
        I.P.h (t,cut Θ a (t,w)) (fderiv ℝ (fun z => cut Θ a (t,z)) w u)
          (fderiv ℝ (fun z => cut Θ a (t,z)) w u) ≤ 2 * (u.1^2 + ‖u.2‖^2) := by
  obtain ⟨Θ,hΘ,hN,he⟩ := (I.conclusions.charts σ).cuts 0 s I.slab.time.1 Subset.rfl
    (fun t ht x => (I.slab.lapse (t,x) ⟨ht,mem_univ x⟩).2) θ a
  refine ⟨Θ,hΘ,hN,fun t ht w u => ?_⟩
  obtain ⟨e,h₁,-,h₂⟩ := he t ht
  have h₃ : ⇑e = fun z => cut Θ a (t,z) := funext h₁
  have h₄ := h₂ w u
  rwa [h₃] at h₄

/-- The inverse slice maps `(t,y) ↦ Ψ_t⁻¹(y)`. -/
def inverse : ℝ × PhaseSpace θ → Space := (I.exists_cut σ a).choose

theorem inverse_slices : SliceDiffeo (Icc 0 s) (fun p : Event => Ψ (I.U σ) p.1 θ p.2)
    (I.inverse σ a) := (I.exists_cut σ a).choose_spec.1

/-- The charts `Φ_t` of the branch σ at the angle θ in the coordinates of the basis a. -/
def chart : Charts I.slab K :=
  phaseCharts I.slab (I.phase σ) a I.lapseSmall I.two_le (I.inverse_slices σ a)
    (I.exists_cut σ a).choose_spec.2.2

theorem chart_phase (p : ChartPoint) : (I.chart σ a).U p = σ.val * I.u σ (p.1,p.2,θ) := rfl

theorem chart_apply {t : ℝ} (ht : t ∈ Icc 0 s) (w : ℝ × X) :
    (I.chart σ a).Φ t w = cut (I.inverse σ a) a (t,w) :=
  phaseCharts_apply I.slab (I.phase σ) a I.lapseSmall I.two_le _ _ ht w

/-- The charts invert `Ψ_t = (U,d_ωU)` and are transported by the flow of nV, so that
`Φ_t = F_t ∘ Ψ_0⁻¹` and `Ψ_t = Ψ_0 ∘ F_t⁻¹`. -/
theorem chart_transport {F G : Event → Space}
    (hF : PrefixFlow (Icc 0 s) (I.P.velocity (I.U σ) θ) F G) {t : ℝ} (ht : t ∈ Icc 0 s) :
    (∀ w, Ψ (I.U σ) t θ ((I.chart σ a).Φ t w) = label a w) ∧
      (∀ x, (I.chart σ a).Φ t ((label a).symm (Ψ (I.U σ) t θ x)) = x) ∧
      (∀ w, (I.chart σ a).Φ t w = F (t,(I.chart σ a).Φ 0 w)) ∧
        ∀ x, Ψ (I.U σ) t θ x = Ψ (I.U σ) 0 θ (G (t,x)) := by
  have hΘ := I.inverse_slices σ a
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr I.slab.time.1.le
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 s) (w : ℝ × X) :
      Ψ (I.U σ) r θ ((I.chart σ a).Φ r w) = label a w := by
    rw [I.chart_apply σ a hr]
    exact hΘ.right r hr (label a w)
  have h₂ (x : Space) : (I.chart σ a).Φ t ((label a).symm (Ψ (I.U σ) t θ x)) = x := by
    rw [I.chart_apply σ a ht]
    exact cut_labels a hΘ ht x
  refine ⟨h₁ t ht,h₂,fun w => ?_,NormalizedPhase.labels_transport (I.phase σ) hF ht⟩
  rw [← h₂ (F (t,(I.chart σ a).Φ 0 w)),NormalizedPhase.labels_constant (I.phase σ) hF ht,
    h₁ 0 h₀,(label a).symm_apply_apply]

/-- The charts are jointly smooth in the time and the three labels, up to the caps. -/
theorem chart_smooth :
    Slab.Smooth (Icc 0 s) (fun p : ℝ × (ℝ × X) => (I.chart σ a).Φ p.1 p.2) := fun p hp => by
  refine (cut_smooth a (I.inverse_slices σ a) p hp).congr ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (I.chart_apply σ a hq.1 q.2).symm

/-- The leaf comparison holds with constant 2. -/
theorem chart_comparison {t : ℝ} (ht : t ∈ Icc 0 s) (w u : ℝ × X) :
    (2:ℝ)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ I.slab.g (t,(I.chart σ a).Φ t w)
      (fderiv ℝ ((I.chart σ a).Φ t) w u) (fderiv ℝ ((I.chart σ a).Φ t) w u) ∧
    I.slab.g (t,(I.chart σ a).Φ t w) (fderiv ℝ ((I.chart σ a).Φ t) w u)
      (fderiv ℝ ((I.chart σ a).Φ t) w u) ≤ 2 * (u.1^2 + ‖u.2‖^2) := by
  have he : ⇑((I.chart σ a).Φ t) = fun z => cut (I.inverse σ a) a (t,z) :=
    funext (I.chart_apply σ a ht)
  have h : (2:ℝ)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ I.P.h (t,cut (I.inverse σ a) a (t,w))
      (fderiv ℝ (fun z => cut (I.inverse σ a) a (t,z)) w u)
        (fderiv ℝ (fun z => cut (I.inverse σ a) a (t,z)) w u) ∧
      I.P.h (t,cut (I.inverse σ a) a (t,w)) (fderiv ℝ (fun z => cut (I.inverse σ a) a (t,z)) w u)
        (fderiv ℝ (fun z => cut (I.inverse σ a) a (t,z)) w u) ≤ 2 * (u.1^2 + ‖u.2‖^2) :=
    (I.exists_cut σ a).choose_spec.2.2 t ht w u
  rw [product_h] at h
  rwa [he]

/-- For each level z the map `(t,y) ↦ (t,Φ_t(z,y))` is a transported null chart of `U = z`. -/
theorem chart_null (z : ℝ) :
    ∃ N : ShortNull.Slab NormalizedPhase.Interval.model I.P.field I.P.clock 0 s 2,
    N.carrier = {q | I.P.clock q ∈ Icc 0 s ∧ I.U σ (I.P.clock q,q.2,θ) = z} ∧
      (∀ q, N.L q = (I.phase σ).family.L q θ) ∧
      ∀ p ∈ ShortNull.Strip 0 s, incl (N.Ψ p) = (p.1,(I.chart σ a).Φ p.1 (z,p.2)) := by
  obtain ⟨N,h₁,h₂,h₃⟩ := (I.exists_cut σ a).choose_spec.2.1 z
  exact ⟨N,h₁,h₂,fun p hp => (h₃ p hp).trans (by rw [I.chart_apply σ a hp.1]; rfl)⟩

end SlabInputs

end Curvature.Optical.FixedFace
