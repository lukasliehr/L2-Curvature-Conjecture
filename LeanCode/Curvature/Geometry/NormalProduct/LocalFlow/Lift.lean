import Curvature.Geometry.NormalProduct.LocalFlow.Basic
import Curvature.Optical.Flow

/-!
# Lifting and projecting normal trajectories

The derivative is taken within the interval, including at the
attained ends. The clock chart sends the ambient velocity to (1,V).
Its differential is injective, so the coordinate equation recovers the
full manifold equation after inverting the chart.

See `st:main:normal-product`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {p : M} {g : BilinearField I M} {D : Set ℝ} {γ : ℝ → M}
    {s : ℝ}

local notation "R" => 𝓘(ℝ,ℝ)
local notation "A" => 𝓘(ℝ,Model)

namespace ClockChart
variable (c : ClockChart I J t p)

theorem path_derivative (hc : ContMDiffOn R I 1 γ D) (hs : s ∈ D)
    (hq : γ s ∈ c.e.source) :
    HasDerivWithinAt (c.e ∘ γ) (mfderiv I A c.e (γ s)
      (mfderivWithin R I γ D s (1:ℝ)) : Model) D s := by
  have hd := (hc.mdifferentiableOn one_ne_zero _ hs).hasMFDerivWithinAt
  have he := (c.smooth hq).mdifferentiableAt (by simp)
  let L : TangentSpace I (γ s) →L[ℝ] Model := mfderiv I A c.e (γ s)
  have H : HasFDerivWithinAt (c.e ∘ γ)
      (L.comp (mfderivWithin R I γ D s) : ℝ →L[ℝ] Model) D s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (he.hasMFDerivAt.comp_hasMFDerivWithinAt s hd)
  exact H.hasDerivWithinAt

variable {U : Set Model} {V : Model → X}
    (hv : ∀ q ∈ c.e.source, c.e q ∈ U →
      (mfderiv I A c.e q (normalVelocity I g t q) : Model) = (1,V (c.e q)))
include hv

theorem project {D' : Set ℝ} (hγ : Orbit I g t D γ) (hs : D' ⊆ D)
    (hn : D'.Nonempty) (hi : D'.OrdConnected)
    (hg : MapsTo γ D' (c.e.source ∩ c.e ⁻¹' U)) :
    Optical.Solution U V D' (fun r => (c.e (γ r)).2) := by
  have he (r) (hr : r ∈ D') : c.e (γ r) = (r,(c.e (γ r)).2) :=
    Prod.ext ((c.time _ (hg hr).1).trans (hγ.level _ (hs hr))) rfl
  refine ⟨hn,hi,continuous_snd.comp_continuousOn
    (c.continuous.comp (hγ.path.continuousOn.mono hs) (fun _ hr => (hg hr).1)),?_,?_⟩
  · intro r hr
    rw [← he r hr]
    exact (hg hr).2
  · intro _ r hr
    have H := c.path_derivative hγ.path (hs hr) (hg hr).1
    rw [hγ.velocity r (hs hr),hv _ (hg hr).1 (hg hr).2,he r hr] at H
    have H' : HasDerivWithinAt (fun r => (c.e (γ r)).2) (V (r,(c.e (γ r)).2)) D r := H.snd
    exact H'.mono hs

theorem lift [IsManifold I 1 M] {z : ℝ → X} (hU : U ⊆ c.W)
    (hJ : D ⊆ J.carrier) (hd : UniqueDiffOn ℝ D)
    (hs : ContDiffOn ℝ ∞ z D) (hz : ∀ r ∈ D, (r,z r) ∈ U)
    (hV : ∀ r ∈ D, HasDerivWithinAt z (V (r,z r)) D r) :
    Orbit I g t D (fun r => c.e.symm (r,z r)) := by
  let η (r : ℝ) := c.e.symm (r,z r)
  have hm (r) (hr : r ∈ D) : (r,z r) ∈ c.e.target := by
    rw [c.target]
    exact ⟨hU (hz _ hr),hJ hr,mem_univ _⟩
  have hc : ContMDiffOn R I 1 η D :=
    (c.inverse_smooth.comp (contMDiffOn_iff_contDiffOn.mpr
      (contDiffOn_id.prodMk hs)) (fun _ hr => hm _ hr)).of_le (by simp)
  refine ⟨hc,fun r hr => c.inverse_time (hm r hr),fun r hr => ?_⟩
  have ha := c.e.map_target (hm r hr)
  have he (u) (hu : u ∈ D) : c.e (η u) = (u,z u) := c.e.right_inv (hm u hu)
  have hx : c.e (η r) ∈ U := by rw [he _ hr]; exact hz _ hr
  have h₁ := c.path_derivative hc hr ha
  have h₂ : HasDerivWithinAt (c.e ∘ η) (1,V (r,z r)) D r :=
    (((hasDerivAt_id' r).hasDerivWithinAt).prodMk (hV r hr)).congr_of_mem he hr
  apply c.injective ha
  have H := (h₁.derivWithin (hd _ hr)).symm.trans (h₂.derivWithin (hd _ hr))
  exact H.trans ((congrArg (fun y => ((1:ℝ),V y)) (he _ hr).symm).trans (hv _ ha hx).symm)

end ClockChart
end Curvature.Temporal
