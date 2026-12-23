import Curvature.Optical.PhaseLevels.Chart
import Curvature.Optical.PhaseLevels.Null

/-!
# Null geometry of the phase chart

Lemma `st:fd031-1:phase-levels`. The product chart of the slab flattens each level up to the caps.
The tangent space is the kernel of the one-sided differential of the phase, and by the phase
equation the metric is degenerate on it, with radical spanned by `n(T+σN) = ∂_t - H_p·∂_x`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

variable {B : NormalBounds} (D : NormalData B)

/-- A level is a smooth embedded null hypersurface which is transverse to the time slices, with
product boundary at the caps. The metric is degenerate on its tangent space in every boundary
chart, at every point including the caps. -/
structure NullLevel (I : Set ℝ) (u : Family) (w : Sphere) (s : ℝ) : Prop where
  transverse : TransverseLevel I u w s
  null : ∀ z ∈ level I u w s, ∀ e : LevelChart I u w s z, D.radical z e.tangent ≠ ⊥

variable {D} {σ : Sign} {I : Set ℝ} {u : Family}

/-- The tangent space of a level in any boundary chart is the kernel of the one-sided
differential of the phase. -/
theorem Phase.level_tangent (hu : D.Phase σ I u) {w : Sphere} {s : ℝ} {z : Event}
    (hz : z ∈ level I u w s) (hd : Dx (slice u z.1) w z.2 ≠ 0) (e : LevelChart I u w s z) :
    e.tangent = LinearMap.ker (differential I u w z).toLinearMap :=
  e.tangent_eq hu.window.interval hu.window.nontrivial hz (hu.differential_at w hz.1)
    (hu.differential_ne hz.1 hd)

/-- Every boundary chart of a level is transverse to the time slices. -/
theorem Phase.chart_transverse (hu : D.Phase σ I u) {w : Sphere} {s : ℝ} {z : Event}
    (hz : z ∈ level I u w s) (hd : Dx (slice u z.1) w z.2 ≠ 0) (e : LevelChart I u w s z) :
    e.Transverse := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hd
  refine e.transverse_of_spatial (v := v) fun h => hv ?_
  have h₁ : ((0:ℝ),v) ∈ e.tangent := h
  rw [hu.level_tangent hz hd e] at h₁
  have h₂ : differential I u w (z.1,z.2) (0,v) = 0 := h₁
  rwa [hu.differential_eq hz.1,mul_zero,zero_add] at h₂

/-- Lemma `st:fd031-1:phase-levels`. If the slab maps `(t,x) ↦ (t,Ψ_t^ω(x))` are smooth
bijections with smooth inverse up to the caps, every level is a smooth embedded null
hypersurface transverse to the time slices, with product boundary. The radical of the metric on
its tangent space is spanned by the future-pointing vector `n(T+σN) = ∂_t - H_p·∂_x`. -/
theorem Phase.phase_levels (hu : D.Phase σ I u)
    (hΨ : ∀ w, ∃ Θ : ℝ × PhaseSpace w → Space, SliceDiffeo I (fun p : Event => Ψ u p.1 w p.2) Θ)
    (w : Sphere) (s : ℝ) :
    D.NullLevel I u w s ∧ ∀ z ∈ level I u w s, ∀ e : LevelChart I u w s z,
      e.Transverse ∧ D.radical z e.tangent = Submodule.span ℝ {D.rayTangent σ u w z} ∧
      D.rayTangent σ u w z = (1,-D.Hp σ z.1 z.2 (momentum u z.1 z.2 w)) ∧
      0 < (D.rayTangent σ u w z).1 ∧ D.spacetime z (D.rayTangent σ u w z) (D.T z) < 0 := by
  obtain ⟨Θ,hΘ⟩ := hΨ w
  have hd : ∀ z ∈ level I u w s, Dx (slice u z.1) w z.2 ≠ 0 :=
    fun z hz => slice_differential_ne hΘ hz.1
  have hr : ∀ z ∈ level I u w s, ∀ e : LevelChart I u w s z,
      D.radical z e.tangent = Submodule.span ℝ {D.rayTangent σ u w z} := by
    intro z hz e
    rw [hu.level_tangent hz (hd z hz) e]
    exact hu.radical_eq (t := z.1) (x := z.2) hz.1 (hd z hz)
  have hf : ∀ z ∈ level I u w s, 0 < (D.rayTangent σ u w z).1 ∧
      D.spacetime z (D.rayTangent σ u w z) (D.T z) < 0 := fun z hz =>
    ⟨(hu.ray_future (t := z.1) (x := z.2) hz.1).1,(hu.ray_future (t := z.1) (x := z.2) hz.1).2.2⟩
  refine ⟨⟨fun z hz => ?_,fun z hz e => ?_⟩,fun z hz e => ⟨hu.chart_transverse hz (hd z hz) e,
    hr z hz e,D.rayTangent_hamilton (t := z.1) (x := z.2) (hu.window.subset hz.1) (hd z hz),
    hf z hz⟩⟩
  · obtain ⟨e,-,-⟩ := exists_levelChart hΘ hz.1 s
    exact ⟨e,hu.chart_transverse hz (hd z hz) e⟩
  · rw [hr z hz e,Ne,Submodule.span_singleton_eq_bot]
    intro h
    have h₁ := (hf z hz).1
    rw [h] at h₁
    exact lt_irrefl _ h₁

end Curvature.Optical.NormalData
