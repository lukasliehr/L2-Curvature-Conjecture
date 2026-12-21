import Curvature.Optical.NormalData.Phase

/-!
# Inverse chart pullback of the spatial metric

Definition `st:fd031-1:normal-data`. The two estimates have the
same constant, in the round dual product norm. No extra uniformity
in a choice of inverses is used.
-/

open Filter Set
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

theorem inverse_differential {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₘ[ℝ] F) (x v : E) :
    fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
  have h := (((e.symm.contDiff.differentiable (by simp)) (e x)).hasFDerivAt.comp x
    ((e.contDiff.differentiable (by simp)) x).hasFDerivAt).fderiv
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he,fderiv_id] at h
  exact DFunLike.congr_fun h.symm v

variable {B : NormalBounds} (D : NormalData B)

def ComparedAt {w : Sphere} (C t : ℝ) (φ : Space → PhaseSpace w) : Prop :=
  ∀ x v, C⁻¹ * ‖fderiv ℝ φ x v‖^2 ≤ bilinear (D.g (t,x)) v v ∧
    bilinear (D.g (t,x)) v v ≤ C * ‖fderiv ℝ φ x v‖^2

def Comparison (I : Set ℝ) (u : Family) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ t ∈ I, ∀ w, D.ComparedAt C t (Ψ u t w)

def pulled {w : Sphere} (t : ℝ) (e : Space ≃ₘ[ℝ] PhaseSpace w)
    (y v z : PhaseSpace w) :=
  bilinear (D.g (t,e.symm y)) (fderiv ℝ e.symm y v) (fderiv ℝ e.symm y z)

def PullbackBounds {w : Sphere} (C t : ℝ) (e : Space ≃ₘ[ℝ] PhaseSpace w) : Prop :=
  ∀ y v, C⁻¹ * ‖v‖^2 ≤ D.pulled t e y v v ∧ D.pulled t e y v v ≤ C * ‖v‖^2

theorem compared_iff_pullback {w : Sphere} (C t : ℝ) (e : Space ≃ₘ[ℝ] PhaseSpace w) :
    D.ComparedAt C t e ↔ D.PullbackBounds C t e := by
  constructor
  · intro h y v
    have hh := h (e.symm y) (fderiv ℝ e.symm y v)
    have hd : fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v :=
      inverse_differential e.symm y v
    rw [hd] at hh
    exact hh
  · intro h x v
    have hh := h (e x) (fderiv ℝ e x v)
    rw [pulled,e.symm_apply_apply,inverse_differential] at hh
    exact hh

def Diffeomorphic (I : Set ℝ) (u : Family) : Prop :=
  ∀ t ∈ I, ∀ w : Sphere, ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Ψ u t w

theorem comparison_iff_pullback {I : Set ℝ} {u : Family} (C : ℝ) (h : Diffeomorphic I u) :
    D.Comparison I u C ↔ 1 ≤ C ∧ ∀ t ∈ I, ∀ w : Sphere,
      ∀ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Ψ u t w → D.PullbackBounds C t e := by
  constructor
  · rintro ⟨hc,hh⟩
    refine ⟨hc,fun t ht w e he => (D.compared_iff_pullback C t e).mp ?_⟩
    rw [he]
    exact hh t ht w
  · rintro ⟨hc,hh⟩
    refine ⟨hc,fun t ht w => ?_⟩
    obtain ⟨e,he⟩ := h t ht w
    rw [← he]
    exact (D.compared_iff_pullback C t e).mpr (hh t ht w e he)

end Curvature.Optical.NormalData
