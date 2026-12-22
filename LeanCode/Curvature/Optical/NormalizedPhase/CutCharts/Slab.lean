import Curvature.Optical.NormalizedPhase.CutCharts.Null
import Curvature.Optical.ShortNull.Slab.Basic

/-!
# Transported null charts of a normalized phase

Lemma `st:fd119-1:cut-charts`, the null charts. The normal product with its clock is an
ambient slab of Definition `st:short-null:setting`. If `n ≤ 1` over `J = [r,s]` and the
slice metrics are comparable with `e_ω` in the label coordinates, then for every z the map
`(t,y) ↦ (t,Φ_t⁻¹(z,y))` is a transported chart of the null hypersurface `U = z` over J.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}
    {Θ : ℝ × PhaseSpace θ → Space} {r s : ℝ}

/-- The normal product is an ambient slab, a Lorentzian four-manifold with spacelike leaves. -/
theorem Product.ambient (P : Product τ m I) : ShortNull.Ambient A P.field P.clock where
  dim := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  atlas := transitions
  metric := P.lorentzian
  clock := P.smooth_clock
  timelike q := by
    rw [Product.clock_square]
    exact neg_lt_zero.mpr (sq_pos_of_pos (inv_pos.mpr (P.n_pos (incl_mem q))))

/-- The comparison `½e_ω ≤ (Φ_t⁻¹)*g(t) ≤ 2e_ω` on `E_ω` at the times of J. -/
def SliceComparable (P : Product τ m I) (Θ : ℝ × PhaseSpace θ → Space) (r s : ℝ) : Prop :=
  ∀ t ∈ Icc r s, ∀ y Y : PhaseSpace θ,
    1/2 * ‖Y‖^2 ≤ P.h (t,Θ (t,y)) (fderiv ℝ (fun y => Θ (t,y)) y Y)
      (fderiv ℝ (fun y => Θ (t,y)) y Y) ∧
    P.h (t,Θ (t,y)) (fderiv ℝ (fun y => Θ (t,y)) y Y) (fderiv ℝ (fun y => Θ (t,y)) y Y) ≤
      2 * ‖Y‖^2

/-- The transported null chart `(t,y) ↦ (t,Φ_t⁻¹(z,y))` of the hypersurface `U = z` over
`[r,s]`, with constant 2. -/
def Phase.cutSlab (h : Phase P U) (a : AngularBasis θ) (hJ : Icc r s ⊆ I) (hrs : r < s)
    (hn : ∀ t ∈ Icc r s, ∀ x, P.n (t,x) ≤ 1)
    (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ) (hb : SliceComparable P Θ r s) (z : ℝ) :
    ShortNull.Slab A P.field P.clock r s 2 where
  ambient := P.ambient
  lt := hrs
  short := by
    have h₀ (t : ℝ) (ht : t ∈ I) : t ∈ Icc 0 τ := by
      obtain h | h := P.interval <;> rw [h] at ht
      exacts [ht,Ico_subset_Icc_self ht]
    linarith [(h₀ r (hJ ⟨le_rfl,hrs.le⟩)).1,(h₀ s (hJ ⟨hrs.le,le_rfl⟩)).2,P.time.2]
  lapse_le q hq := by
    rw [Product.lapse_eq]
    exact hn _ hq _
  one_le := one_le_two
  carrier := {q | P.clock q ∈ Icc r s ∧ P.lift U (q,θ) = z}
  L q := h.family.L q θ
  Ψ := P.sheet Θ a z
  embedding := sheet_embedding hJ hΘ h hrs.le
  image := sheet_image hJ hΘ
  extension _ hp _ hc := sheet_extension hJ hΘ hp hc
  over_time _ hp := clock_sheet (hJ hp.1)
  velocity _ hp := sheet_velocity h hJ hΘ hp hrs
  orthogonal _ hp v := (sheet_tangent h hJ hΘ hp hrs _).mp ⟨v,rfl⟩
  bounds _ hp v := by
    rw [← one_div]
    exact sheet_bounds h hJ hΘ hp hrs (hb _ hp.1) v

end Curvature.Optical.NormalizedPhase
