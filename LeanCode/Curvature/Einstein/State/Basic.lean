import Curvature.Einstein.IterationSetting
import Curvature.Einstein.Reduction.Rows
import Curvature.Wave.Representatives
import Curvature.Sobolev.WeightedEmbedding

/-!
# Curves at all integer Sobolev orders

Definition 27.33. Use a single spatial representative with each
integer Fourier lift required to represent its class. Smoothness in
time is imposed separately from the numerical multi-index norm.

See `st:fd029-3:state`, `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

abbrev Field (V : Type*) := ℝ → Domain → V

abbrev Order (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ) :=
  Hs.realSpace (m:ℝ) 3 V

def size {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) (u : Domain → V) : ℝ :=
  (Weighted.unweightedNorm ⊤ m u).toReal

def pathSize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (I : Set ℝ)
    (m : ℕ) (u : Field V) : ℝ := sSup ((fun t => size m (u t)) '' I)

def BCPath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (I : Set ℝ)
    (k : ℕ∞) (u : Field V) : Prop :=
  ∃ w : ℝ → Domain →ᵇ V, ContDiffOn ℝ k w I ∧ ∀ t ∈ I, ⇑(w t) = u t

def L2Path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (I : Set ℝ)
    (k : ℕ∞) (u : Field V) : Prop :=
  ∃ w : ℝ → L2Class 3 V, ContDiffOn ℝ k w I ∧ ∀ t ∈ I, ⇑(w t) =ᵐ[volume] u t

def jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : MultiIndex 3) (u : Field V) : Field V := fun t => Mixed.derivs axis α (u t)

structure BoundedJets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Set ℝ) (k : ℕ∞) (u : Field V) : Prop where
  smooth : ∀ t ∈ I, ContDiff ℝ ∞ (u t)
  bounded : ∀ α, BCPath I k (jets α u)

structure Curve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (I : Set ℝ) (k : ℕ∞) (u : Field V) : Prop where
  continuous : ∀ t ∈ I, Continuous (u t)
  lift : ∀ m : ℕ, ∃ w : ℝ → Order V m, ContDiffOn ℝ k w I ∧
    ∀ t ∈ I, (Hs.realPhysical (Nat.cast_nonneg m) (w t) : Domain → V) =ᵐ[volume] u t

namespace Curve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : Field V} (h : Curve I k u)

def atOrder (m : ℕ) := (h.lift m).choose

theorem regular (m : ℕ) : ContDiffOn ℝ k (h.atOrder m) I := (h.lift m).choose_spec.1

theorem represents (m : ℕ) {t : ℝ} (ht : t ∈ I) :
    (Hs.realPhysical (Nat.cast_nonneg m) (h.atOrder m t) : Domain → V) =ᵐ[volume] u t :=
  (h.lift m).choose_spec.2 t ht

theorem unique (m : ℕ) {t : ℝ} (ht : t ∈ I) (v : Order V m)
    (hv : (Hs.realPhysical (Nat.cast_nonneg m) v : Domain → V) =ᵐ[volume] u t) :
    v = h.atOrder m t :=
  Hs.realPhysical_injective (Nat.cast_nonneg m) (Lp.ext (hv.trans (h.represents m ht).symm))

theorem representative (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ I) :
    Hs.realRepresentative (h.atOrder m t) = u t := by
  have hs : (↑(3:ℕ) : ℝ)/2 < m := by
    have he : (2:ℝ) ≤ m := by exact_mod_cast hm
    norm_num; linarith
  exact (Continuous.ae_eq_iff_eq volume (Hs.realRepresentative_continuous hs _) (h.continuous t ht)).mp
    ((Hs.realRepresentative_ae hs _ (Nat.cast_nonneg m)).trans (h.represents m ht))

include h in
theorem smooth {t : ℝ} (ht : t ∈ I) : ContDiff ℝ ∞ (u t) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_infty.mpr
  intro m
  rw [← h.representative (m+2) (by omega) ht]
  exact (Hs.realRepresentative_contDiff (k := m)
    (by push_cast; norm_num) _).contDiffOn

end Curve
end Curvature.Einstein.Iteration
