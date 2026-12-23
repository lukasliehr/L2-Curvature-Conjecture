import Curvature.Optical.MassiveShear.Coefficients.Map

/-!
# The inverse differential of the optical coordinates

For `st:fd116-1:coefficients`. The differential `D_xΦ` in the frame of a patch is bounded in both
directions, so it stays in a compact set of invertible matrices. Its inverse `C` satisfies that
`C-Oᵀ` has order `3/2`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open NormalData (Ψ)
open NormalizedPhase (labelIso)
open Sharp (X)

/-- Isometric labels preserve the two bounds, up to the norms of the splitting. -/
private theorem label_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : V ≃ₗᵢ[ℝ] Space) {f : Space → V} {x : Space} (hf : DifferentiableAt ℝ f x) {Λ : ℝ}
    (hΛ : ∀ v, ‖fderiv ℝ f x v‖ ≤ Λ * ‖v‖ ∧ ‖v‖ ≤ Λ * ‖fderiv ℝ f x v‖)
    {D : Space →L[ℝ] ℝ × X} (hD : HasFDerivAt (fun y => join (l (f y))) D x) :
    D ∈ Bilipschitz (max (‖(join : Space →L[ℝ] ℝ × X)‖ * |Λ|)
      (|Λ| * ‖(join.symm : ℝ × X →L[ℝ] Space)‖)) := by
  have h₁ : HasFDerivAt (fun y => l (f y))
      ((l.toContinuousLinearEquiv : V →L[ℝ] Space).comp (fderiv ℝ f x)) x :=
    l.toContinuousLinearEquiv.hasFDerivAt.comp x hf.hasFDerivAt
  have h₂ : HasFDerivAt (fun y => join (l (f y))) ((join : Space →L[ℝ] ℝ × X).comp
      ((l.toContinuousLinearEquiv : V →L[ℝ] Space).comp (fderiv ℝ f x))) x :=
    join.hasFDerivAt.comp x h₁
  rw [hD.unique h₂]
  constructor
  · intro v
    refine ((join : Space →L[ℝ] ℝ × X).le_opNorm (l (fderiv ℝ f x v))).trans ?_
    rw [l.norm_map]
    refine (mul_le_mul_of_nonneg_left ((hΛ v).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (norm_nonneg v))) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · intro v
    have h₃ := (join.symm : ℝ × X →L[ℝ] Space).le_opNorm (join (l (fderiv ℝ f x v)))
    rw [show (join.symm : ℝ × X →L[ℝ] Space) (join (l (fderiv ℝ f x v))) = l (fderiv ℝ f x v)
      from join.symm_apply_apply _,l.norm_map] at h₃
    refine ((hΛ v).2.trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) (norm_nonneg _))).trans ?_
    refine (mul_le_mul_of_nonneg_left h₃ (abs_nonneg Λ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch) {z : ℝ × Space × X}

private theorem slice_differentiable {G : Geometry S} (hc : G.Coordinates) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space) (ϑ : X) :
    DifferentiableAt ℝ (Ψ G.phase.u t (P.ang ϑ)) x := by
  obtain ⟨e,he⟩ := hc.diffeo t ht (P.ang ϑ)
  have h₀ : (Ψ G.phase.u t (P.ang ϑ)) = e := funext fun x => (he x).symm
  rw [h₀]
  exact e.contMDiff.contDiff.contDiffAt.differentiableAt (by simp)

private theorem slice_deriv {G : Geometry S} (h : G.Exterior) {t : ℝ} (ht : t ∈ Icc 0 S)
    (x : Space) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    HasFDerivAt (fun y => join (labelIso (P.a (P.ang ϑ)) (Ψ G.phase.u t (P.ang ϑ) y)))
      (sx (G.mapA P) (t,x,ϑ)) x :=
  Symbol.hasFDerivAt_position (h.mapA P).smooth ht x hϑ

/-- The spatial differential in the components is bounded in both directions. -/
theorem Coordinates.map_bilipschitz {G : Geometry S} (hc : G.Coordinates) (h : G.Exterior) :
    ∃ Λ : ℝ, 2 ≤ Λ ∧ ∀ z ∈ (G.box P.toWindow).dom, sx (G.mapA P) z ∈ Bilipschitz Λ := by
  obtain ⟨Λ,hΛ⟩ := hc.bounds
  suffices hs : ∃ Λ' : ℝ, ∀ z ∈ (G.box P.toWindow).dom, sx (G.mapA P) z ∈ Bilipschitz Λ' by
    obtain ⟨Λ',h'⟩ := hs
    exact ⟨max 2 Λ',le_max_left _ _,fun z hz => Bilipschitz.mono (le_max_right 2 Λ') (h' z hz)⟩
  refine ⟨max (‖(join : Space →L[ℝ] ℝ × X)‖ * |Λ|) (|Λ| * ‖(join.symm : ℝ × X →L[ℝ] Space)‖),?_⟩
  rintro ⟨t,x,ϑ⟩ hz
  have h₁ := slice_differentiable P hc hz.1 x ϑ
  have h₂ := slice_deriv P h hz.1 x hz.2.2
  exact label_bounds (V := PhaseSpace (P.ang ϑ)) (labelIso (P.a (P.ang ϑ)))
    (f := Ψ G.phase.u t (P.ang ϑ)) (x := x) h₁ (Λ := Λ) (hΛ t hz.1 (P.ang ϑ) x)
    (D := sx (G.mapA P) (t,x,ϑ)) h₂

/-- The inverse `C` of the spatial differential. -/
def invC (z : ℝ × Space × X) : ℝ × X →L[ℝ] Space := (sx (G.mapA P) z).inverse

section Both

variable {G} (hc : G.Coordinates) (h : G.Exterior)
include hc h

theorem Coordinates.map_invertible (hz : z ∈ (G.box P.toWindow).dom) :
    (sx (G.mapA P) z).IsInvertible := by
  obtain ⟨Λ,-,hΛ⟩ := hc.map_bilipschitz P h
  exact bilipschitz_invertible Λ (hΛ z hz)

/-- The inverse differential is flat up to order `3/2`. -/
theorem Coordinates.invC_sub :
    Symbol (G.box P.toWindow) (3/2) fun z => G.invC P z - P.frameT z.2.2 := by
  obtain ⟨Λ,h₂,hΛ⟩ := hc.map_bilipschitz P h
  refine (Symbol.comp_sub isOpen_invertible (bilipschitz_compact (by linarith))
    (bilipschitz_invertible Λ) contDiffOn_inverse (h.mapA_zero P)
    (Symbol.angle P.frameL_smooth) hΛ (fun z _ => Bilipschitz.mono h₂ (P.frameL_bilipschitz z.2.2))
    (h.mapA_sub P)).congr fun z _ => ?_
  rw [P.frameL_inverse]
  rfl

theorem Coordinates.invC_zero : Symbol (G.box P.toWindow) 0 (G.invC P) :=
  (hc.invC_sub P h).of_sub (by norm_num) (Symbol.angle P.frameT_smooth)

theorem Coordinates.invC_map (hz : z ∈ (G.box P.toWindow).dom) (v : Space) :
    G.invC P z (sx (G.mapA P) z v) = v := by
  obtain ⟨e,he⟩ := hc.map_invertible P h hz
  rw [invC,← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

theorem Coordinates.map_invC (hz : z ∈ (G.box P.toWindow).dom) (w : ℝ × X) :
    sx (G.mapA P) z (G.invC P z w) = w := by
  obtain ⟨e,he⟩ := hc.map_invertible P h hz
  rw [invC,← he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply w

end Both

end Geometry
end Curvature.Optical.MassiveShear
