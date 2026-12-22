import Curvature.Optical.RayVariation.Transport

/-!
# Slice diffeomorphisms of a phase and uniqueness

Lemma `st:fd031-1:phase-transport`, second part. The seed chart composed with the phase chart
is a smooth left inverse of the ray projection. Therefore both slice maps are diffeomorphisms
onto their targets at every time of the phase, and the values along the rays determine it.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family} {t : ℝ}

theorem Rays.F_smooth (R : D.Rays σ) (ht : t ∈ Icc 0 B.L) (w : Sphere) :
    ContDiff ℝ ∞ (fun y => R.F (t,y,w)) := (fixed_angle R.smoothF w).spatial ht

/-- The signed seed chart with its two differential bounds. -/
theorem seed_chart (D : NormalData B) (σ : Sign) (w : Sphere) :
    ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Φ D.a σ w ∧ DifferentialBound e B.A₀ ∧
      DifferentialBound e.symm B.A₀ := signed_charts D.smooth_a D.charts σ w

namespace Phase

variable (hu : D.Phase σ I u) (R : D.Rays σ) (ht : t ∈ I) (w : Sphere)
include hu ht

/-- The inverse of the ray projection is the seed chart inverse composed with the phase chart. -/
theorem ray_inverse {e : Space ≃ₘ[ℝ] PhaseSpace w} (he : ⇑e = Φ D.a σ w) :
    (∀ y, e.symm (Ψ u t w (R.F (t,y,w))) = y) ∧ ∀ x, R.F (t,e.symm (Ψ u t w x),w) = x := by
  have hl (y : Space) : e.symm (Ψ u t w (R.F (t,y,w))) = y := by
    rw [hu.transport R ht y w,← he,e.symm_apply_apply]
  exact ⟨hl,right_of_left (R.F_smooth (hu.window.subset ht) w)
    (e.symm.contDiff.comp ((Ψ_smooth hu.smooth w).spatial ht)) hl⟩

/-- Lemma `st:fd031-1:phase-transport`, both slice maps are diffeomorphisms. -/
theorem diffeomorphisms :
    (∃ e : Space ≃ₘ[ℝ] Space, ⇑e = fun y => R.F (t,y,w)) ∧
      ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Ψ u t w := by
  obtain ⟨e,he,-⟩ := D.seed_chart σ w
  obtain ⟨hl,hr⟩ := hu.ray_inverse R ht w he
  have hF := R.F_smooth (hu.window.subset ht) w
  have hΨ := (Ψ_smooth hu.smooth w).spatial ht
  have hG : ContDiff ℝ ∞ (fun x => e.symm (Ψ u t w x)) := e.symm.contDiff.comp hΨ
  refine ⟨⟨diffeo hF hG hl hr,rfl⟩,⟨diffeo hΨ (hF.comp e.symm.contDiff) (fun x => hr x) ?_,rfl⟩⟩
  intro z
  change Ψ u t w (R.F (t,e.symm z,w)) = z
  rw [hu.transport R ht _ w,← he,e.apply_symm_apply]

omit R in
/-- Lemma `st:fd031-1:phase-transport`, two phases agree on the common interval. -/
theorem unique {J : Set ℝ} {v : Family} (hv : D.Phase σ J v) (ht' : t ∈ J) (x : Space)
    (w : Sphere) : u (t,x,w) = v (t,x,w) := by
  obtain ⟨R⟩ := D.ray_existence σ
  obtain ⟨e,he,-⟩ := D.seed_chart σ w
  rw [← (hu.ray_inverse R ht w he).2 x,hu.scalar_transport R ht,hv.scalar_transport R ht']

omit ht in
theorem diffeomorphic : Diffeomorphic I u := fun _ ht w =>
  (hu.diffeomorphisms (D.ray_existence σ).some ht w).2

end Phase
end Curvature.Optical.NormalData
