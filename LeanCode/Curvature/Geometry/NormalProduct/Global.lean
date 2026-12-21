import Curvature.Geometry.NormalProduct.Global.Endpoints
import Curvature.Geometry.NormalProduct.Global.Level
import Curvature.Geometry.NormalProduct.LocalFlow

/-!
# Global maximal normal trajectories

Steps 1–2 of `st:main:normal-product`. Relative open intervals give the
maximal orbit, and an endpoint limit gives an attained time by uniform
local existence. The full Cauchy test forces the domain to be the
entire clock interval. Neither endpoint has to be present in advance.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ} {p q : M}

namespace Space

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t) (ht : SmoothScalar I t)

include h ht

theorem orbit_local : Orbit.Local I g J t := by
  intro p
  obtain ⟨W,ho,hc,hp,he⟩ := h.local_orbit ht p
  exact ⟨W ∩ J.carrier,Orbit.Window.of_open J ho hc,⟨hp,h.slab.values p⟩,he⟩

variable [T2Space M]

theorem orbit_agree : Orbit.Agree I g t :=
  by
    intro D D' γ η h₁ h₂ hc hc' _ hs hs' he
    exact h₁.agree h₂ h ht hc hc' hs hs' he

variable (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)

include hall

theorem global_orbit (p : M) : ∃ γ, Orbit I g t J.carrier γ ∧ γ (t p) = p := by
  obtain ⟨D,γ,hd⟩ := (h.orbit_local ht).through p
  obtain ⟨L,ζ,hζ⟩ := Orbit.exists_maximal (h.orbit_agree ht) hd
  refine ⟨ζ,?_,hζ.initial⟩
  rw [← hζ.full h (h.orbit_local ht) (h.orbit_agree ht) hall]
  exact hζ.solution

/-- The selected total representative matters only on the clock domain. -/
def trajectory (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    (p : M) : ℝ → M :=
  (h.global_orbit ht hall p).choose

theorem trajectory_orbit (p : M) : Orbit I g t J.carrier (h.trajectory ht hall p) :=
  (h.global_orbit ht hall p).choose_spec.1

theorem trajectory_initial (p : M) : h.trajectory ht hall p (t p) = p :=
  (h.global_orbit ht hall p).choose_spec.2

theorem trajectory_level (p : M) (hs : s ∈ J.carrier) : t (h.trajectory ht hall p s) = s :=
  (h.trajectory_orbit ht hall p).level s hs

/-- Maximality against arbitrary intervals, even when they are not
relatively open in J. The domain inclusion follows from the clock. -/
theorem trajectory_maximal (hγ : Orbit I g t D γ) (hc : D.OrdConnected)
    (hp : t p ∈ D) (he : γ (t p) = p) :
    D ⊆ J.carrier ∧ EqOn (h.trajectory ht hall p) γ D := by
  have hd : D ⊆ J.carrier := fun r hr => (hγ.level r hr) ▸ h.slab.values (γ r)
  have hh := (h.trajectory_orbit ht hall p).agree hγ h ht J.connected hc (h.slab.values p) hp
    ((h.trajectory_initial ht hall p).trans he.symm)
  exact ⟨hd,hh.mono (subset_inter hd Subset.rfl)⟩

/-- The extension property needs only the ODE and the initial point.
In particular no level equation or inclusion of domains is assumed. -/
theorem maximal_of_velocity (hc : D.OrdConnected) (hp : t p ∈ D) (he : γ (t p) = p)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ D)
    (hv : ∀ s ∈ D, mfderivWithin 𝓘(ℝ,ℝ) I γ D s (1:ℝ) = normalVelocity I g t (γ s)) :
    D ⊆ J.carrier ∧ EqOn (h.trajectory ht hall p) γ D :=
  h.trajectory_maximal ht hall (Orbit.of_velocity h hc hp he hγ hv) hc hp he

theorem trajectory_unique (hγ : Orbit I g t J.carrier γ) (he : γ (t p) = p) :
    EqOn (h.trajectory ht hall p) γ J.carrier :=
  (h.trajectory_maximal ht hall hγ J.connected (h.slab.values p) he).2

theorem maximal_orbit (p : M) : Orbit.Maximal I g J t p J.carrier (h.trajectory ht hall p) where
  window := ⟨Subset.rfl,J.connected,fun _ _ => self_mem_nhdsWithin⟩
  mem := h.slab.values p
  initial := h.trajectory_initial ht hall p
  solution := h.trajectory_orbit ht hall p
  covers hγ := h.trajectory_maximal ht hall hγ.solution hγ.window.connected hγ.mem hγ.initial

/-- Uniqueness as a function on the actual interval subtype. -/
theorem unique_trajectory (p : M) :
    ∃! f : J → M, ∃ γ, Orbit I g t J.carrier γ ∧ γ (t p) = p ∧ ∀ u : J, f u = γ u.val := by
  refine ⟨fun u => h.trajectory ht hall p u.val,
    ⟨_,h.trajectory_orbit ht hall p,h.trajectory_initial ht hall p,fun _ => rfl⟩,?_⟩
  rintro f ⟨γ,hγ,he,hf⟩
  exact funext fun u => (hf u).trans (h.trajectory_unique ht hall hγ he u.property).symm

theorem trajectory_rebase (p : M) (hs : s ∈ J.carrier) :
    EqOn (h.trajectory ht hall (h.trajectory ht hall p s)) (h.trajectory ht hall p) J.carrier := by
  apply h.trajectory_unique ht hall (h.trajectory_orbit ht hall p)
  rw [h.trajectory_level ht hall p hs]

end Space
end Curvature.Temporal
