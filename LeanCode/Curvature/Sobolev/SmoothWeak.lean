import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Extension.Ball.Density.Approximation.Norms
import Curvature.Harmonic.Spaces

/-!
# Weak derivatives of a smooth array

`st:fm030-6:smooth-weak` (part06.tex, lines 2495–2526). The same
classical partials, including the empty derivative, give the Cartesian
Sobolev data on every relatively compact open subset. In dimension three
they also give the ordered derivative classes used for harmonic charts.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Distributions

noncomputable section

namespace Curvature.Sobolev

open Extension.Ball.Density (CartesianData)

variable {d m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens (Domain d)} {u : Domain d → F} {p : ℝ≥0∞}

theorem smooth_weak (hu : ContDiffOn ℝ m u Ω) (α : MultiIndex d) (hα : (∑ i, α i) ≤ m)
    (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (Domain d)), φ x • directional (coordinateDirections α) u x) =
      ((-1 : ℝ) ^ (∑ i, α i)) •
        ∫ x in (Ω : Set (Domain d)), directional (coordinateDirections α) φ x • u x := by
  rw [directional_testD]
  exact (classical_weak hu α hα).1.equation φ

/-- Only finiteness of the classical norms needs to be assumed.
Local integrability from the weak identity supplies measurability. -/
theorem smooth_weak_global (hu : ContDiffOn ℝ m u Ω)
    (h : ∀ α ∈ indices d m, eLpNorm (directional (coordinateDirections α) u)
      p (volume.restrict (Ω : Set (Domain d))) < ⊤) :
    CartesianData Ω m p u (fun α => directional (coordinateDirections α) u) := by
  intro α hα
  have hw := (classical_weak hu α (mem_indices.mp hα)).1
  exact ⟨hw, (HasWeakDeriv.target hw).aestronglyMeasurable, h α hα⟩

theorem smooth_weak_local (hu : ContDiffOn ℝ m u Ω) (p : ℝ≥0∞) (V : Opens (Domain d))
    (hk : IsCompact (closure (V : Set (Domain d))))
    (hs : closure (V : Set (Domain d)) ⊆ (Ω : Set (Domain d))) :
    CartesianData V m p u (fun α => directional (coordinateDirections α) u) := by
  have hV := subset_closure.trans hs
  letI : IsFiniteMeasure (volume.restrict (V : Set (Domain d))) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  apply smooth_weak_global (hu.mono hV)
  intro α hα
  have hc := (directional_contDiffOn (k := 0) (vs := coordinateDirections α) Ω.isOpen hu
    (by simpa using mem_indices.mp hα)).continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  exact (MemLp.of_bound (p := p) ((hc.mono hV).aestronglyMeasurable V.isOpen.measurableSet)
    C ((ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))).2

end Curvature.Sobolev

namespace Curvature.Harmonic

open Sobolev
open Weighted (StringIndex directions vol)
open Extension.Ball.Density (CartesianData)

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Weighted.Region} {u : X → F} {p : ℝ≥0∞}

/-- Every ordered slot uses the class of its multiplicity index. -/
theorem wkp_of_cartesian {U : MultiIndex 3 → X → F} (h : CartesianData Ω m p u U) :
    ∃ v : Wkp F Ω m p, jetValue v.val =ᵐ[vol Ω] u := by
  let A (j : Fin (m+1)) (x : X) : Array F j.val :=
    WithLp.toLp 2 fun σ => U (Weighted.multiplicity σ) x
  have ha (j : Fin (m+1)) (σ : StringIndex j.val) :
      Weighted.multiplicity σ ∈ indices 3 m :=
    Weighted.mem_indices.mpr ((Weighted.degree_multiplicity σ).trans_le (Nat.le_of_lt_succ j.isLt))
  have hm (j : Fin (m+1)) : MemLp (A j) p (vol Ω) :=
    memLp_piLp_iff.mpr fun σ => (h _ (ha j σ)).2
  let v : WeakJet F Ω m p := fun j => (hm j).toLp _
  have hw (j : Fin (m+1)) (σ : StringIndex j.val) :
      HasWeakDeriv volume Ω (directions σ) u (fun x => v j x σ) := by
    refine (HasWeakDeriv.perm (h _ (ha j σ)).1 (Weighted.directions_perm σ).symm).congr
      EventuallyEq.rfl ?_
    filter_upwards [(hm j).coeFn_toLp] with x hx
    exact (congrArg (fun z : Array F j.val => z σ) hx).symm
  have he : jetValue v =ᵐ[vol Ω] u := by
    have hd : HasWeakDeriv volume Ω (directions (default : StringIndex 0)) u (jetValue v) :=
      hw 0 default
    have hz : directions (default : StringIndex 0) = [] :=
      List.length_eq_zero_iff.mp (by simp [directions])
    rw [hz] at hd
    exact (weakDeriv_nil_iff.mp hd).2.symm
  exact ⟨⟨v,fun j σ => (hw j σ).congr he.symm EventuallyEq.rfl⟩,he⟩

theorem smooth_wkp (hu : ContDiffOn ℝ m u Ω)
    (h : ∀ α ∈ indices 3 m, eLpNorm (directional (coordinateDirections α) u) p (vol Ω) < ⊤) :
    ∃ v : Wkp F Ω m p, jetValue v.val =ᵐ[vol Ω] u :=
  wkp_of_cartesian (smooth_weak_global hu h)

theorem smooth_wloc (hu : ContDiffOn ℝ m u Ω) (p : ℝ≥0∞) : Wloc Ω m p u :=
  fun V hk hs => wkp_of_cartesian (smooth_weak_local hu p V hk hs)

end Curvature.Harmonic
