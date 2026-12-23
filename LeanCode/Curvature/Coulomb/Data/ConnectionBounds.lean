import Curvature.Coulomb.Data.ConnectionPaths
import Curvature.Coulomb.Data.Rotation
import Curvature.Coulomb.Window.ValueMaps

/-!
# Regularity and Sobolev bound for the connection

Lemma `st:fd042-1:connection-bounds`. The rotational one-form of a frame on buffer data and its
external derivative are products of paths, with one factor in `Hʳ` and all others in `C_b^r`. The
comparison of the metric with the Euclidean one gives the intrinsic `L²` bounds, and the Sobolev
inequality for smooth one-forms applies on each complete leaf. A singleton is included.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Sobolev (classicalGradient)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

theorem _root_.Curvature.Coulomb.Window.SobolevPath.memLp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {a b t : ℝ} {k : ℕ∞} {r : ℕ} {f : ℝ → X → V}
    (h : SobolevPath a b k r f) (ht : t ∈ Icc a b) : MemLp (f t) 2 volume := by
  obtain ⟨F,-,h⟩ := h
  exact (memLp_congr_ae (h t ht)).mp (Lp.memLp _)

namespace BufferData

variable {s b c l C_S H : ℝ} (B : BufferData s b c l C_S H) {E : Fin 3 → Event → X}

/-- **Lemma** `st:fd042-1:connection-bounds`. -/
theorem connection_bounds
    (hF : ∀ t (ht : t ∈ Icc s b), Frame (Leaf.metric B.space (B.time ht)) fun i x => E i (t,x))
    (hE : ∀ r, BoundedPath s b ⊤ r fun t x => frameArray fun i => E i (t,x))
    (hd : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x => frameArray fun i =>
      E i (t,x)) :
    (∀ r, SobolevPath s b ⊤ r fun t => slotArray (Leaf.rotation B.space E t)) ∧
    (∀ r, SobolevPath s b ⊤ r fun t =>
      slotArray (Leaf.covariant B.space (Leaf.rotation B.space E) t)) ∧
    ∀ t (ht : t ∈ Icc s b),
      let hg := Leaf.riemannian B.space (B.time ht)
      let Γ := Leaf.rotation B.space E t
      Γ = rotational hg.toSmoothMetric (fun i x => E i (t,x)) ∧
      Leaf.covariant B.space (Leaf.rotation B.space E) t = cov hg.toSmoothMetric Γ ∧
      IsSlice hg ∧ Smooth Γ ∧ (∀ x w, Γ x w ∈ Skew₃) ∧
      IsH1 hg Γ (cov hg.toSmoothMetric Γ) ∧
      IsH1 hg (skewValues Γ) (skewValues (cov hg.toSmoothMetric Γ)) ∧
      eLpNorm (length hg Γ) 6 (volumeMeasure hg) ≤
        ENNReal.ofReal C_S * eLpNorm (length hg (cov hg.toSmoothMetric Γ)) 2 (volumeMeasure hg) ∧
      size hg 6 Γ ≤ C_S * size hg 2 (cov hg.toSmoothMetric Γ) := by
  let g : ℝ → BilinearField I X := fun t x => B.space.h (t,x)
  have hg (t : ℝ) (ht : t ∈ Icc s b) : IsRiemannian I (g t) := Leaf.riemannian B.space (B.time ht)
  have hr (t : ℝ) (ht : t ∈ Icc s b) : Leaf.rotation B.space E t =
      rotational (hg t ht).toSmoothMetric fun i x => E i (t,x) :=
    Leaf.rotation_eq B.space (B.time ht) E
  have hc (t : ℝ) (ht : t ∈ Icc s b) : Leaf.covariant B.space (Leaf.rotation B.space E) t =
      cov (hg t ht).toSmoothMetric (Leaf.rotation B.space E t) :=
    Leaf.covariant_eq B.space (Leaf.rotation B.space E) (B.time ht)
  have hs (t : ℝ) (ht : t ∈ Icc s b) (i : Fin 3) : ContDiff ℝ ∞ fun x => E i (t,x) :=
    contDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x => E i (t,x))).mp
      ((hF t ht).smooth i))
  have hS (t : ℝ) (ht : t ∈ Icc s b) : Smooth (Leaf.rotation B.space E t) := by
    rw [hr t ht]
    exact rotational_smooth (hg t ht) (hF t ht)
  have hp₁ := rotational_path hg B.metric_path B.bounded_inverse B.bounded_metric hs hE hd hr
  have hp₂ := cov_path hg B.metric_path B.bounded_inverse hS hp₁ hc
  refine ⟨hp₁,hp₂,fun t ht => ?_⟩
  have hm := (hS t ht).mem_of_array (hg t ht) B.one_le (B.comparable t ht) one_le_two
    ((hp₁ 0).memLp ht).2
  have hS' := (hS t ht).derivative (hg t ht).toSmoothMetric
  have hm' : Mem (hg t ht) 2 (cov (hg t ht).toSmoothMetric (Leaf.rotation B.space E t)) := by
    refine hS'.mem_of_array (hg t ht) B.one_le (B.comparable t ht) one_le_two ?_
    rw [← hc t ht]
    exact ((hp₂ 0).memLp ht).2
  have h₁ : IsH1 (hg t ht) (Leaf.rotation B.space E t)
      (cov (hg t ht).toSmoothMetric (Leaf.rotation B.space E t)) :=
    ⟨hm,hm',(hS t ht).weak (hg t ht).toSmoothMetric⟩
  have h₂ := sobolev_field (B.sobolev t ht) (B.isSlice ht) (Or.inl rfl) (hS t ht) hm.finite
    hm'.finite
  refine ⟨hr t ht,hc t ht,B.isSlice ht,hS t ht,fun x w => ?_,h₁,h₁.mapValues _,h₂,?_⟩
  · rw [hr t ht]
    exact rotational_skew (hg t ht) (hF t ht) x w
  · have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm'.finite.ne) h₂
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans B.one_le_S)] at h₃

end BufferData
end Curvature.Coulomb
