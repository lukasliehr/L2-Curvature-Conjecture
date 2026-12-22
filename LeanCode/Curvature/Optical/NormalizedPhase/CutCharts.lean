import Curvature.Optical.NormalizedPhase.CutCharts.Leaf

/-!
# Transported null charts and spatial leaf charts

Lemma `st:fd119-1:cut-charts`. The hypotheses are those of the text: Φ₀ is a diffeomorphism,
`n ≤ 1` over J and `½e_ω ≤ (Φ_t⁻¹)*g(t) ≤ 2e_ω` for the inverse at each time of J. The inverses
are the slices of one map smooth up to the caps, and this map gives both families of charts,
for every orthonormal identification of the covectors at ω with ℝ².
-/

open Module Set Manifold IsManifold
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

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family} {r s : ℝ}

/-- The comparison for the inverse of each slice map is the one for their common extension. -/
theorem comparable_of_slices {Θ : ℝ × PhaseSpace θ → Space}
    (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ) (hJ : Icc r s ⊆ I)
    (hb : ∀ t ∈ Icc r s, ∀ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ → ∀ y Y : PhaseSpace θ,
      1/2 * ‖Y‖^2 ≤ P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
        P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2) :
    SliceComparable P Θ r s := fun t ht y Y => by
  obtain ⟨e,h1,h2⟩ := hΘ.slice (hJ ht)
  have hf : ⇑e.symm = fun y => Θ (t,y) := funext h2
  have h := hb t ht e (funext h1) y Y
  rwa [hf] at h

/-- Lemma `st:fd119-1:cut-charts`. For every z the map `(t,y) ↦ (t,Φ_t⁻¹(z,y))` is a transported
null chart of `U = z` over `[r,s]`, with the null normal L of the phase, and at each time of
`[r,s]` the map `Φ_t⁻¹` is a spatial leaf chart for `U(t,·,ω)`, both of constant 2. -/
theorem cut_charts (h : Phase P U) (a : AngularBasis θ)
    (h₀ : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U 0 θ) (hJ : Icc r s ⊆ I) (hrs : r < s)
    (hn : ∀ t ∈ Icc r s, ∀ x, P.n (t,x) ≤ 1)
    (hb : ∀ t ∈ Icc r s, ∀ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ → ∀ y Y : PhaseSpace θ,
      1/2 * ‖Y‖^2 ≤ P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
        P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2) :
    ∃ Θ : ℝ × PhaseSpace θ → Space, SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ ∧
      (∀ z : ℝ, ∃ S : ShortNull.Slab A P.field P.clock r s 2,
        S.carrier = {q | P.clock q ∈ Icc r s ∧ U (P.clock q,q.2,θ) = z} ∧
        (∀ q, S.L q = h.family.L q θ) ∧
        ∀ p ∈ ShortNull.Strip r s, incl (S.Ψ p) = (p.1,Θ (p.1,label a (z,p.2)))) ∧
      ∀ t ∈ Icc r s, ∃ e : (ℝ × X) ≃ₘ[ℝ] Space, (∀ z, e z = Θ (t,label a z)) ∧
        (∀ z, U (t,e z,θ) = z.1) ∧ ∀ z w : ℝ × X,
          (2:ℝ)⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ∧
            P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ≤ 2 * (w.1^2 + ‖w.2‖^2) := by
  obtain ⟨e₀,he₀⟩ := h₀
  obtain ⟨F,G,hF,-⟩ := (Phase.flow.{0} h θ).2
  have hΘ := (slice_transport h hF he₀).2.2
  have hc := comparable_of_slices hΘ hJ hb
  exact ⟨_,hΘ,fun z => ⟨h.cutSlab a hJ hrs hn hΘ hc z,rfl,fun _ => rfl,
    fun _ hp => incl_sheet (hJ hp.1)⟩,fun _ ht => leaf_chart hΘ a hJ hc ht⟩

end Curvature.Optical.NormalizedPhase
