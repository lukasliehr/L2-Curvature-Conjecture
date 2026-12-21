import Curvature.Geometry.TimeCut.Parametrization.Paths

/-!
# Orbits of the clock-normal velocity

For `st:main:normal-product` an orbit on D is represented by a total
function. Regularity and the velocity at attained ends are within D.
The clock identity is recorded explicitly for subsequent gluing.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

local notation "R" => 𝓘(ℝ,ℝ)

structure Orbit (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (D : Set ℝ) (γ : ℝ → M) : Prop where
  path : ContMDiffOn R I 1 γ D
  level : ∀ s ∈ D, t (γ s) = s
  velocity : ∀ s ∈ D, mfderivWithin R I γ D s (1:ℝ) = normalVelocity I g t (γ s)

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ}

namespace Orbit

theorem mono (h : Orbit I g t D γ) (hsub : D' ⊆ D) (hc : D'.OrdConnected)
    (hne : D'.Nontrivial) : Orbit I g t D' γ := by
  refine ⟨h.path.mono hsub,fun _ hs => h.level _ (hsub hs),fun r hr => ?_⟩
  have hd := (h.path.mdifferentiableOn one_ne_zero r (hsub hr)).hasMFDerivWithinAt
  rw [(hd.mono hsub).mfderivWithin ((Time.uniqueDiff hc hne).uniqueMDiffOn _ hr),h.velocity _ (hsub hr)]

theorem congr (h : Orbit I g t D γ) (he : EqOn η γ D) : Orbit I g t D η := by
  refine ⟨h.path.congr he,fun r hr => by rw [he hr,h.level r hr],fun r hr => ?_⟩
  have hd : (mfderivWithin R I η D r : ℝ →L[ℝ] E) = (mfderivWithin R I γ D r : ℝ →L[ℝ] E) :=
    mfderivWithin_congr_of_mem (I := R) (I' := I) he hr
  exact (DFunLike.congr_fun hd (1:ℝ)).trans ((h.velocity r hr).trans
    (congrArg (fun q => (normalVelocity I g t q : E)) (he hr).symm))

theorem chart_deriv [IsManifold I 1 M] (h : Orbit I g t D γ) (hs : s ∈ D)
    {a : M} (ha : γ s ∈ (extChartAt I a).source) :
    HasDerivWithinAt (fun r => extChartAt I a (γ r))
      (chartD I a (γ s) (normalVelocity I g t (γ s))) D s := by
  have hd := (h.path.mdifferentiableOn one_ne_zero _ hs).hasMFDerivWithinAt
  have he : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (γ s) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have H : HasFDerivWithinAt (fun r => extChartAt I a (γ r))
      ((chartD I a (γ s)).comp (mfderivWithin R I γ D s) : ℝ →L[ℝ] E) D s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (he.hasMFDerivAt.comp_hasMFDerivWithinAt s hd)
  rw [← h.velocity s hs]
  exact H.hasDerivWithinAt

end Orbit

theorem Parametrization.orbit {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N] [IsManifold I 1 M] {J : Time.Domain} {F : ℝ × N → M}
    (P : Parametrization I g J t F) (x : N) : Orbit I g t J.carrier (fun s => F (s,x)) :=
  ⟨P.path_regular x,fun _ hs => P.level _ hs x,fun _ hs => P.path_velocity hs x⟩

end Curvature.Temporal
