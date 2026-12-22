import Curvature.Optical.Transported.Components
import Curvature.Optical.ClosedData.Screen

/-!
# The projected spacetime connection in the transported basis

In `st:fm113-1:transported-connection` the slice-plane vectors span
the two-dimensional common kernel. Projection onto that screen
therefore recovers the coefficients from the metric pairings.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (basis SlabField)
open ClosedData
open Along (cov)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder a c X

theorem ZIn_mem (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    P.ZIn ρ z v ∈ (d.screenIn hρ (P.mem hz) hx).plane := by
  rw [d.screenIn_iff]
  exact ⟨by rw [P.ZIn_apply hρ hz hx],P.dU_zero hρ hz hx v⟩

theorem ZIn_injective (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) : Function.Injective (P.ZIn ρ z) := by
  intro v w he
  rw [P.ZIn_apply hρ hz hx,P.ZIn_apply hρ hz hx] at he
  exact P.immersion z hz ((Atlas.differential hρ hx).injective (congrArg Prod.snd he))

/-- The actual map from the parameter plane onto the full screen. -/
def screenEquiv (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) :
    X ≃ₗ[ℝ] (d.screenIn hρ (P.mem hz) hx).plane := by
  let L := (P.ZIn ρ z).toLinearMap.codRestrict _ (P.ZIn_mem hρ hz hx)
  have hi : Function.Injective L :=
    fun _ _ he => P.ZIn_injective hρ hz hx (congrArg Subtype.val he)
  have hr : finrank ℝ X = finrank ℝ (d.screenIn hρ (P.mem hz) hx).plane :=
    (show finrank ℝ X = 2 from finrank_euclideanSpace_fin).trans
      (d.screenIn_rank hρ (P.mem hz) hx).symm
  exact LinearEquiv.ofBijective L
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hr).mp hi⟩

theorem screenEquiv_apply (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    (P.screenEquiv hρ hz hx v).val = P.ZIn ρ z v := rfl

theorem project_eq (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (Y : ℝ × E) (v : X)
    (he : ∀ w : X, d.metricIn ρ (P.ΦIn ρ z) Y (P.ZIn ρ z w) = P.γ z v w) :
    (d.screenIn hρ (P.mem hz) hx).proj Y = P.ZIn ρ z v := by
  have hm := (d.screenIn_valid hρ (P.mem hz) hx).proj_mem Y
  obtain ⟨b,hb⟩ := (P.screenEquiv hρ hz hx).surjective ⟨_,hm⟩
  have h₀ : P.ZIn ρ z b = (d.screenIn hρ (P.mem hz) hx).proj Y := congrArg Subtype.val hb
  have hv : b = v := by
    apply (P.γ_invertible hz).injective
    ext w
    rw [← P.metric_pair hρ hz hx,h₀,← he w]
    exact (d.screenIn hρ (P.mem hz) hx).proj_pair Y (P.screenEquiv hρ hz hx w)
  rw [← h₀,hv]

theorem projected_derivativeZ (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    (d.screenIn hρ (P.mem hz) hx).proj (P.derivativeZ ρ z v) = P.ZIn ρ z (P.A z v) :=
  P.project_eq hρ hz hx _ _ fun w =>
    (P.derivativeZ_K hρ hz hx v w).trans (P.A_apply hz v w).symm

theorem Dt_Z (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (i : Fin 2) :
    (d.screenIn hρ (P.mem hz) hx).proj (P.derivativeZ ρ z (basis i)) =
      ∑ j, (∑ k, bilinear (P.K z) (basis i) (basis k) * P.G z k j) • P.ZIn ρ z (basis j) := by
  rw [P.projected_derivativeZ hρ hz hx,P.A_expansion hz,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

/-- Dual rule with the actual projection in the screen, using the
parameter components of the covector. -/
theorem Dt_dual_projected (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (p : SlabField 0 1) (i : Fin 2) :
    oneFormEquiv X (P.Dt p z) (basis i) =
      derivWithin (fun t => oneFormEquiv X (p (t,z.2)) (basis i)) (Icc a c) z.1 -
      oneFormEquiv X (p z) ((P.screenEquiv hρ hz hx).symm
        ((d.screenIn_valid hρ (P.mem hz) hx).project (P.derivativeZ ρ z (basis i)))) := by
  have he : (d.screenIn_valid hρ (P.mem hz) hx).project (P.derivativeZ ρ z (basis i)) =
      P.screenEquiv hρ hz hx (P.A z (basis i)) :=
    Subtype.ext (P.projected_derivativeZ hρ hz hx (basis i))
  rw [he,LinearEquiv.symm_apply_apply,P.Dt_dual]

end Curvature.Optical.Transported
