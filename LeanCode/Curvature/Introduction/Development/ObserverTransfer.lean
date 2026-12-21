import Curvature.Introduction.Development.Observer
import Curvature.Introduction.Development.ObserverTransfer.Isometry
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Observer norms under capped isometries

Lemma `st:fm208-2:observer-transfer`. Restrict the given isometry to
each full leaf by smooth corestriction, and compose with the two leaf
diffeomorphisms forgetting cut membership. Both fundamental forms, the
volume radii and all observer sums below are in the original developments.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

private theorem uncapped_form {M N A B : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace X M] [ChartedSpace X N] [ChartedSpace X A] [ChartedSpace X B]
    (a : A ≃ₘ^∞⟮S,S⟯ M) (b : B ≃ₘ^∞⟮S,S⟯ N) (e : A ≃ₘ^∞⟮S,S⟯ B)
    {g : BilinearField S M} {f : BilinearField S N}
    (he : inducedField S S e (inducedField S S b f) = inducedField S S a g) :
    inducedField S S (a.symm.trans (e.trans b)) f = g := by
  have H := IsometricPullback.symm a he.symm
  rw [IsometricPullback.induced_comp e.contMDiff b.contMDiff,
    IsometricPullback.induced_comp a.symm.contMDiff (b.contMDiff.comp e.contMDiff)] at H
  exact H

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    {g : BilinearField I M} {f : BilinearField I' N} {J J' : Time.Forward}
    {t : M → ℝ} {u : N → ℝ} {D D' : MaximalData} {ι : D.M → M} {ι' : D'.M → N}
    {P : ℝ × D.M → M} {P' : ℝ × D'.M → N}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain u s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain u s)]
    (d₁ : Development D I J g t ι P) (d₂ : Development D' I' J' f u ι' P')

attribute [local instance] Temporal.Space.leaf_countable

/-- All corresponding leaves, including both caps. The explicit point
identity identifies the leaf isometry with the restriction of F. -/
theorem observer_transfer (hd₁ : d₁.Smooth) (hd₂ : d₂.Smooth)
    {a b d : ℝ} (hab : a < b) (hK : Icc a b ⊆ J.carrier)
    (hL : Icc (a+d) (b+d) ⊆ J'.carrier) :
    let K := Time.Domain.closedInterval hab
    let L := Time.Domain.closedInterval (add_lt_add_left hab d)
    let C := TimeCut.restrict d₁.space (K := K) hK
    let C' := TimeCut.restrict d₂.space (K := L) hL
    letI := C.charts
    letI := C.manifold
    letI := C'.charts
    letI := C'.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    letI := leafCharts (t := u) (K := L) (J := J'.toDomain) hL
    letI := leafManifold (t := u) (K := L) (J := J'.toDomain) hL
    ∀ F : (C.temporalSpace d₁.space hK).ClockIsometry (C'.temporalSpace d₂.space hL) d,
    ∀ s : K,
      let r : L := ⟨s.val+d,add_le_add_left s.property.1 d,add_le_add_left s.property.2 d⟩
      let x : J := K.inclusion hK s
      let y : J' := L.inclusion hL r
      ∃ e : Leaf J.toDomain t x ≃ₘ^∞⟮S,S⟯ Leaf J'.toDomain u y,
        (∀ p, (e p).val =
          (F.map ((leafDiffeomorph (t := t) (K := K) (J := J.toDomain) hK s).symm p).val).val) ∧
        inducedField S S e (inducedField S I' (Temporal.inclusion J'.toDomain u y) f) =
          inducedField S I (Temporal.inclusion J.toDomain t x) g ∧
        inducedField S S e (d₂.space.spacelike y).k = (d₁.space.spacelike x).k ∧
        (∀ ρ : ℝ, 0 < ρ →
          volumeRadius (d₁.space.slab.slice_metric x) ρ = volumeRadius (d₂.space.slab.slice_metric y) ρ) ∧
        (∀ m : ℕ, d₁.H x m = d₂.H y m) := by
  intro K L C C'
  letI := C.charts
  letI := C.manifold
  letI := C'.charts
  letI := C'.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := leafCharts (t := u) (K := L) (J := J'.toDomain) hL
  letI := leafManifold (t := u) (K := L) (J := J'.toDomain) hL
  intro F s r x y
  let A := leafDiffeomorph (t := t) (K := K) (J := J.toDomain) hK s
  let B := leafDiffeomorph (t := u) (K := L) (J := J'.toDomain) hL r
  have hr : r.val = s.val + d := rfl
  let e := A.symm.trans ((F.leaf hr).trans B)
  have hc := C.smooth_clock hd₁
  have hc' := C'.smooth_clock hd₂
  obtain ⟨hg,hk⟩ := F.forms hr hc hc'
  have he : inducedField S S e (inducedField S I' (Temporal.inclusion J'.toDomain u y) f) =
      inducedField S I (Temporal.inclusion J.toDomain t x) g := by
    refine uncapped_form A B (F.leaf hr) ?_
    rw [C.leaf_isometry d₁.space hK s,C'.leaf_isometry d₂.space hL r] at hg
    exact hg
  refine ⟨e,fun _ => rfl,he,?_,fun ρ _ => IsometricPullback.volumeRadius_eq e
    (d₁.space.slab.slice_metric x) (d₂.space.slab.slice_metric y) he ρ,fun m => ?_⟩
  · refine uncapped_form A B (F.leaf hr) ?_
    rw [← C.leaf_second d₁.space d₁.product hK s,← C'.leaf_second d₂.space d₂.product hL r] at hk
    exact hk
  · exact (C.H_eq d₁.space hK s m).symm.trans
      ((F.H_eq hr hc hc' m).trans (C'.H_eq d₂.space hL r m))

end Curvature.Development
