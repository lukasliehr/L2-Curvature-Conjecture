import Curvature.Optical.SignedFaces.Comparison
import Curvature.Optical.SignedFaces.Labels

/-!
# The first energies of a signed face

`st:fd149-2:first-energies`. The seven weighted plane energies of `χ, ζ, k_P, κ, κ̄, d, ν`
are computed in a transported chart of the whole face. Two such charts differ by a change of labels
which does not depend on the time and preserves the metric, the lapse and the time connection.
The sum of the energies therefore belongs to the face.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere planeAt)
open FixedFace (form_scalar form_covector form_bilinear)
open FixedFace.Traces (openStrip openStrip_sub sectionMetric)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open PlaneEnergy (Relabel)
open RaySup (strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ} {W : SignedFaces D} {σ : Sign} {θ : Sphere}
    {v K K₂ K' K₂' : ℝ}

namespace FaceChart

variable (C : FaceChart W σ θ v K) (hK : K ≤ K') (h₂ : 2 ≤ K') {z : ℝ × X}

theorem plane_metric (hz : z ∈ strip S) (w w' : X) :
    ((C.traces hK h₂).plane.P z.1).g z.2 w w' = D.field (C.Φ z) (C.E z w) (C.E z w') := by
  rw [C.E_pair hz]
  exact DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).sections_eq hz.1 z.2) w) w'

theorem plane_connection (hz : z ∈ strip S) (w w' : X) :
    ((C.traces hK h₂).plane.P z.1).g z.2 ((C.traces hK h₂).plane.A z w) w' =
      lapse A D.field (cutClock D.times) (C.Φ z) *
        W.chi σ θ (C.Φ z) (C.E z w) (C.E z w') := by
  have h := ((C.traces hK h₂).drift_pair hz w w').trans
    (congrArg₂ (· * ·) (C.read_lapse hK h₂ hz) (C.read_chi hK h₂ hz w w'))
  exact (DFunLike.congr_fun
    (DFunLike.congr_fun ((C.traces hK h₂).sections_eq hz.1 z.2) _) w').trans h

variable (C₂ : FaceChart W σ θ v K₂) (hK₂ : K₂ ≤ K₂') (h₂' : 2 ≤ K₂')

/-- The change of labels preserves the plane data of a face. -/
def relabel : Relabel (C.traces hK h₂).plane (C₂.traces hK₂ h₂').plane where
  map := C.change C₂
  metric t ht x u w := by
    have hz : ((t,x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ x⟩
    have hz' : ((t,C.change C₂ x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ _⟩
    exact (C.plane_metric hK h₂ hz u w).trans
      ((C.change_value C₂ (fun p x y => D.field p x y) hz u w).trans
        (C₂.plane_metric hK₂ h₂' hz' _ _).symm)
  lapse t ht x := by
    have hz : ((t,x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ x⟩
    have hz' : ((t,C.change C₂ x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ _⟩
    exact (C.read_lapse hK h₂ hz).trans
      ((congrArg (lapse A D.field (cutClock D.times)) (C.change_apply C₂ hz)).trans
        (C₂.read_lapse hK₂ h₂' hz').symm)
  connection t ht x w := by
    have hz : ((t,x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ x⟩
    have hz' : ((t,C.change C₂ x) : ℝ × X) ∈ strip S := ⟨ht,mem_univ _⟩
    let H₁ := (C.traces hK h₂).plane
    let H₂ := (C₂.traces hK₂ h₂').plane
    let L := fderiv ℝ (C.change C₂) x
    let P := H₂.P t
    have hs (y : X) : ∃ y', L y' = y := by
      let φ := C.change C₂
      refine ⟨fderiv ℝ φ.symm (φ x) y,?_⟩
      have h₁ := (φ.symm.contMDiff.contDiff.differentiable (by simp) (φ x)).hasFDerivAt
      have h₂ : HasFDerivAt φ (fderiv ℝ φ x) (φ.symm (φ x)) := by
        rw [φ.symm_apply_apply]
        exact (φ.contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
      have hc := h₂.comp (φ x) h₁
      have he : φ ∘ φ.symm = id := funext φ.apply_symm_apply
      rw [he] at hc
      exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id _)) y
    have hm (u u' : X) : (H₁.P t).g x u u' = P.g (C.change C₂ x) (L u) (L u') :=
      (C.plane_metric hK h₂ hz u u').trans
        ((C.change_value C₂ (fun p x y => D.field p x y) hz u u').trans
          (C₂.plane_metric hK₂ h₂' hz' _ _).symm)
    have ha (u' : X) : P.g (C.change C₂ x) (L (H₁.A (t,x) w)) (L u') =
        P.g (C.change C₂ x) (H₂.A (t,C.change C₂ x) (L w)) (L u') :=
      (hm _ _).symm.trans ((C.plane_connection hK h₂ hz w u').trans
        ((C.change_value C₂ (fun p x y => lapse A D.field (cutClock D.times) p * W.chi σ θ p x y)
          hz w u').trans (C₂.plane_connection hK₂ h₂' hz' _ _).symm))
    let a := L (H₁.A (t,x) w)
    let b := H₂.A (t,C.change C₂ x) (L w)
    obtain ⟨u',hu⟩ := hs (a - b)
    have h₀ : P.g (C.change C₂ x) (a - b) (a - b) = 0 := by
      calc P.g (C.change C₂ x) (a - b) (a - b) = P.g (C.change C₂ x) (a - b) (L u') := by rw [hu]
        _ = P.g (C.change C₂ x) a (L u') - P.g (C.change C₂ x) b (L u') := by
          rw [map_sub]
          rfl
        _ = 0 := sub_eq_zero.mpr (ha u')
    refine sub_eq_zero.mp (by_contra fun hne => ?_)
    exact (P.positive (C.change C₂ x) (a - b) hne).ne' h₀

/-- Covector fields of the slab have corresponding components in two charts. -/
theorem rel_one {a : ℝ × X → X →L[ℝ] ℝ} {a₂ : ℝ × X → X →L[ℝ] ℝ}
    {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ a (strip S)) (ha₂ : ContDiffOn ℝ ∞ a₂ (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w, a z w = ℓ (C.Φ z) (C.E z w))
    (hi₂ : ∀ z ∈ openStrip S, ∀ w, a₂ z w = ℓ (C₂.Φ z) (C₂.E z w))
    (hℓ : ∀ Y, SmoothField A Y → SmoothScalar A fun p => ℓ p (Y p)) :
    (C.relabel hK h₂ C₂ hK₂ h₂').Rel (FixedFace.covector a) (FixedFace.covector a₂) := by
  intro z hz w
  have hz' : ((z.1,C.change C₂ z.2) : ℝ × X) ∈ strip S := ⟨hz.1,mem_univ _⟩
  rw [form_covector,form_covector]
  exact (C.read_one ha hi hℓ hz _).trans
    ((C.change_value C₂ (fun p x _ => ℓ p x) hz (w 0) 0).trans
      (C₂.read_one ha₂ hi₂ hℓ hz' _).symm)

theorem rel_two {B B₂ : ℝ × X → Chart.Form X}
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (strip S)) (hB₂ : ContDiffOn ℝ ∞ B₂ (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w w', B z w w' = β (C.Φ z) (C.E z w) (C.E z w'))
    (hi₂ : ∀ z ∈ openStrip S, ∀ w w', B₂ z w w' = β (C₂.Φ z) (C₂.E z w) (C₂.E z w'))
    (hβ : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun p => β p (Y p) (Z p)) :
    (C.relabel hK h₂ C₂ hK₂ h₂').Rel (FixedFace.bilinear B) (FixedFace.bilinear B₂) := by
  intro z hz w
  have hz' : ((z.1,C.change C₂ z.2) : ℝ × X) ∈ strip S := ⟨hz.1,mem_univ _⟩
  rw [form_bilinear,form_bilinear]
  exact (C.read_two hB hi hβ hz _ _).trans
    ((C.change_value C₂ (fun p x y => β p x y) hz (w 0) (w 1)).trans
      (C₂.read_two hB₂ hi₂ hβ hz' _ _).symm)

theorem rel_zero {f f₂ : ℝ × X → ℝ} {u : D.times × Space → ℝ}
    (hf : EqOn f (fun z => u (C.Φ z)) (strip S)) (hf₂ : EqOn f₂ (fun z => u (C₂.Φ z)) (strip S)) :
    (C.relabel hK h₂ C₂ hK₂ h₂').Rel (FixedFace.scalar f) (FixedFace.scalar f₂) := by
  intro z hz w
  have hz' : ((z.1,C.change C₂ z.2) : ℝ × X) ∈ strip S := ⟨hz.1,mem_univ _⟩
  rw [form_scalar,form_scalar]
  exact (hf hz).trans ((congrArg u (C.change_apply C₂ hz)).trans (hf₂ hz').symm)

/-- **Each of the seven energies is the same in all transported charts of the face.** -/
theorem energy_eq : ∀ i, (C.traces hK h₂).plane.E ((C.traces hK h₂).ordinary i).2 =
    (C₂.traces hK₂ h₂').plane.E ((C₂.traces hK₂ h₂').ordinary i).2
  | 0 => (C.rel_two hK h₂ C₂ hK₂ h₂' (C.traces hK h₂).chi_smooth (C₂.traces hK₂ h₂').chi_smooth
      (fun _ hz w w' => (DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).chi_inner hz) w)
        w').trans (C.pull_two hK h₂ (fun _ x y => W.inner_chi σ θ x y) hz w w'))
      (fun _ hz w w' => (DFunLike.congr_fun (DFunLike.congr_fun
        ((C₂.traces hK₂ h₂').chi_inner hz) w) w').trans
          (C₂.pull_two hK₂ h₂' (fun _ x y => W.inner_chi σ θ x y) hz w w'))
      fun _ _ => W.smooth_chi σ θ).energy ((C.traces hK h₂).ordinary_smooth 0)
        ((C₂.traces hK₂ h₂').ordinary_smooth 0)
  | 1 => (C.rel_one hK h₂ C₂ hK₂ h₂' (C.traces hK h₂).zeta_smooth (C₂.traces hK₂ h₂').zeta_smooth
      (fun _ hz w => (DFunLike.congr_fun ((C.traces hK h₂).zeta_inner hz) w).trans
        (C.pull_one hK h₂ (fun _ x => W.inner_zeta σ θ x) hz w))
      (fun _ hz w => (DFunLike.congr_fun ((C₂.traces hK₂ h₂').zeta_inner hz) w).trans
        (C₂.pull_one hK₂ h₂' (fun _ x => W.inner_zeta σ θ x) hz w))
      fun _ => W.smooth_zeta σ θ).energy ((C.traces hK h₂).ordinary_smooth 1)
        ((C₂.traces hK₂ h₂').ordinary_smooth 1)
  | 2 => (C.rel_two hK h₂ C₂ hK₂ h₂' (C.traces hK h₂).kP_smooth (C₂.traces hK₂ h₂').kP_smooth
      (fun _ hz w w' => (DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).kP_inner hz) w)
        w').trans (C.pull_two hK h₂ (fun _ x y => W.inner_kP σ θ x y) hz w w'))
      (fun _ hz w w' => (DFunLike.congr_fun (DFunLike.congr_fun ((C₂.traces hK₂ h₂').kP_inner hz) w)
        w').trans (C₂.pull_two hK₂ h₂' (fun _ x y => W.inner_kP σ θ x y) hz w w'))
      fun _ _ => D.smooth_second).energy ((C.traces hK h₂).ordinary_smooth 2)
        ((C₂.traces hK₂ h₂').ordinary_smooth 2)
  | 3 => (C.rel_one hK h₂ C₂ hK₂ h₂' (C.traces hK h₂).kappa_smooth (C₂.traces hK₂ h₂').kappa_smooth
      (fun _ hz w => (DFunLike.congr_fun ((C.traces hK h₂).kappa_inner hz) w).trans
        (C.pull_one hK h₂ (fun _ x => W.inner_kappa σ θ x) hz w))
      (fun _ hz w => (DFunLike.congr_fun ((C₂.traces hK₂ h₂').kappa_inner hz) w).trans
        (C₂.pull_one hK₂ h₂' (fun _ x => W.inner_kappa σ θ x) hz w))
      fun _ => W.smooth_kappa σ θ).energy ((C.traces hK h₂).ordinary_smooth 3)
        ((C₂.traces hK₂ h₂').ordinary_smooth 3)
  | 4 => (C.rel_one hK h₂ C₂ hK₂ h₂' (C.traces hK h₂).kappaBar_smooth
      (C₂.traces hK₂ h₂').kappaBar_smooth
      (fun _ hz w => (DFunLike.congr_fun ((C.traces hK h₂).kappaBar_inner hz) w).trans
        (C.pull_one hK h₂ (fun _ x => W.inner_kappaBar σ θ x) hz w))
      (fun _ hz w => (DFunLike.congr_fun ((C₂.traces hK₂ h₂').kappaBar_inner hz) w).trans
        (C₂.pull_one hK₂ h₂' (fun _ x => W.inner_kappaBar σ θ x) hz w))
      fun _ => W.smooth_kappaBar σ θ).energy ((C.traces hK h₂).ordinary_smooth 4)
        ((C₂.traces hK₂ h₂').ordinary_smooth 4)
  | 5 => (C.rel_zero hK h₂ C₂ hK₂ h₂' (C.read_eq hK h₂ (W.inner_d σ θ)
        (Coarea.scalar_contMDiff (W.smooth_d σ θ)).continuous)
      (C₂.read_eq hK₂ h₂' (W.inner_d σ θ)
        (Coarea.scalar_contMDiff (W.smooth_d σ θ)).continuous)).energy
      ((C.traces hK h₂).ordinary_smooth 5) ((C₂.traces hK₂ h₂').ordinary_smooth 5)
  | 6 => (C.rel_zero hK h₂ C₂ hK₂ h₂' (C.read_eq hK h₂ (W.inner_nu σ θ)
        (Coarea.scalar_contMDiff (W.smooth_nu σ θ)).continuous)
      (C₂.read_eq hK₂ h₂' (W.inner_nu σ θ)
        (Coarea.scalar_contMDiff (W.smooth_nu σ θ)).continuous)).energy
      ((C.traces hK h₂).ordinary_smooth 6) ((C₂.traces hK₂ h₂').ordinary_smooth 6)

end FaceChart

end Curvature.Optical.SignedFaces
