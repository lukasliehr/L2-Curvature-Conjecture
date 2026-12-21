import Curvature.Registration.Reference.Second
import Curvature.Registration.Graph.Basic

/-!
# The reference chart in the registration setting

Condition (E2) of `st:registration:reference-setting`. These identities
relate the coordinate normal, the terminal vector data and the geometric
vacuum condition on the open past region of the reference chart.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Reference

open Scalar (Target)
open Harmonic (X)
open Atlas (differential)

local notation "I" => 𝓘(ℝ,Target)
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M]
    (R : Reference M) {p : M}

theorem futureAxis {U : Set Target} (hU : U ⊆ R.V) : FutureAxis R.G R.ν U := by
  intro x hx
  exact ⟨R.time_timelike (hU hx),
    ((R.future_iff_time (hU hx) _).mp (R.ν_future (hU hx))).2⟩

theorem T_coordinate (hp : p ∈ R.y.source) (i : Fin 4) :
    mvfderiv I (fun q => R.y q i) p (R.T p) = R.ν (R.y p) i := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj i
  have hh := act_coord R.chart hp (f := fun q => R.y q i) (a := L)
    EventuallyEq.rfl L.differentiableAt R.T
  rw [R.T_chart hp,L.fderiv] at hh
  exact hh

theorem vacuumOn :
    R.metric.toSmoothMetric.VacuumOn {p | p ∈ R.y.source ∧ R.τ p < 0} := by
  rintro p ⟨hp,ht⟩
  ext v
  have he : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact R.ricciValue hp ht _ _

theorem choice {Q₂ : Set Target} {N : Type*} {Y₁ : N → Target}
    (hk : IsCompact Q₂) (hs : Q₂ ⊆ R.V) (hb : ∃ C : ℝ, ∀ x, ‖Y₁ x‖ ≤ C) :
    Nonempty (Terminal.Choice R.G R.ν Q₂ Y₁) :=
  Terminal.choice R.isMetricOn R.ν_smooth R.ν_unit R.frame hk hs hb

theorem Y₁_coordinate {N : Type*} {ψ : N → M} {κ : N → ℝ} {x : N}
    (hx : ψ x ∈ R.y.source) (i : Fin 4) :
    Terminal.Y₁ κ (R.y ∘ ψ) R.ν x i =
      κ x * mvfderiv I (fun q => R.y q i) (ψ x) (R.T (ψ x)) := by
  rw [R.T_coordinate hx]
  rfl

theorem zeroLevel_immersion {x : X} (hx : x ∈ R.zeroDomain) :
    Function.Injective (mfderiv S I R.zeroLevel x) := by
  have hi : (mfderiv I I R.y.symm (Einstein.point 0 x)).IsInvertible := by
    generalize he : Einstein.point 0 x = y
    have hy : y ∈ R.V := he ▸ (show Einstein.point 0 x ∈ R.V from hx)
    obtain ⟨p,hp,rfl⟩ := R.y.surjOn hy
    exact ⟨(differential R.chart hp).symm,rfl⟩
  intro u v huv
  rw [R.zeroLevel_deriv hx,R.zeroLevel_deriv hx] at huv
  exact Einstein.CanonicalData.slice_injective (hi.injective huv)

theorem zeroLevel_metric {x : X} (hx : x ∈ R.zeroDomain) (u v : X) :
    inducedField S I R.zeroLevel R.g x u v =
      R.G (Einstein.point 0 x) (Einstein.point 0 u) (Einstein.point 0 v) := by
  rw [inducedField_apply,R.zeroLevel_deriv hx,R.zeroLevel_deriv hx]
  rfl

theorem zeroLevel_positive {x : X} (hx : x ∈ R.zeroDomain) {v : X} (hv : v ≠ 0) :
    0 < inducedField S I R.zeroLevel R.g x v v := by
  rw [R.zeroLevel_metric hx]
  exact R.space _ hx _ rfl ((map_ne_zero_iff _ Einstein.CanonicalData.slice_injective).mpr hv)

theorem zeroLevel_normal {x : X} (hx : x ∈ R.zeroDomain) (v : X) :
    R.g (R.zeroLevel x) (R.T (R.zeroLevel x)) (mfderiv S I R.zeroLevel x v) = 0 := by
  rw [R.zeroLevel_deriv hx,zeroLevel,R.T_push hx]
  exact R.ν_orthogonal hx (w := Einstein.point 0 v) rfl

end Curvature.Registration.Reference
