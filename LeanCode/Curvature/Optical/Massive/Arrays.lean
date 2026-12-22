import Curvature.Optical.Massive.Arrays.Complex
import Curvature.Optical.Massive.Arrays.Embedding
import Curvature.Optical.Massive.Arrays.Multiplier
import Curvature.Optical.Massive.Arrays.Time

/-!
# Estimates on fixed real and complex component lists

Lemma 76.13 (`st:ff110-1:arrays`). A single constant covers all
fixed-order estimates. The input dimensions are real dimensions.
For complex Euclidean lists `complex_iff` identifies the same bound
with that on the original complex Sobolev space. The time-dependent
block estimate uses the separate geometric constant `bulkCost`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

open Sobolev (Gradient HasWeakGradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

def cost (m n : ℕ) :=
  max 1 (max fourCost (max supCost (max Multiplier.cost
    ((m:ℝ) * n * max Sharp.ProductEnvelope.cost Multiplier.cost))))

theorem cost_bounds (m n : ℕ) :
    1 ≤ cost m n ∧ fourCost ≤ cost m n ∧ supCost ≤ cost m n ∧
    Multiplier.cost ≤ cost m n ∧
    (m:ℝ) * n * Sharp.ProductEnvelope.cost ≤ cost m n ∧
    (m:ℝ) * n * Multiplier.cost ≤ cost m n := by
  unfold cost
  have h : 0 ≤ (m:ℝ) * n := by positivity
  have hp := mul_le_mul_of_nonneg_left (le_max_left Sharp.ProductEnvelope.cost Multiplier.cost) h
  have hm := mul_le_mul_of_nonneg_left (le_max_right Sharp.ProductEnvelope.cost Multiplier.cost) h
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hp.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))),
    hm.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))⟩

theorem embeddings (m n : ℕ) {v : X → W} :
    (Bound (1/2) v B → eLpNorm v 4 volume ≤ ENNReal.ofReal (cost m n) * ENNReal.ofReal B) ∧
    (Bound (3/2) v B → eLpNorm v ⊤ volume ≤ ENNReal.ofReal (cost m n) * ENNReal.ofReal B) := by
  obtain ⟨_,h₄,hs,_⟩ := cost_bounds m n
  exact ⟨fun h => h.four.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₄) _),
    fun h => h.sup.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs) _)⟩

theorem products (C₀ : Cutoff) (β : V →L[ℝ] W →L[ℝ] E)
    {u : X → V} {v : X → W} (ha : a ∈ Icc (1/2:ℝ) 1)
    (hu : Bound a u B) (hv : Bound 1 v C) :
    Bound (a/2) (fun x => β (u x) (v x))
      (cost (finrank ℝ V) (finrank ℝ W) * ‖β‖ * B * C) := by
  have h := (cost_bounds (finrank ℝ V) (finrank ℝ W)).2.2.2.2.1
  exact (product C₀ ha rfl β hu hv).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (norm_nonneg β)) hu.nonneg) hv.nonneg)

theorem half_product (C₀ : Cutoff) (β : V →L[ℝ] W →L[ℝ] E)
    {m : X → V} {g : X → Gradient 2 V} {v : X → W}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    (hv : Bound (1/2) v B) :
    Bound (1/2) (fun x => β (m x) (v x))
      (cost (finrank ℝ V) (finrank ℝ W) * ‖β‖ * (Multiplier.size m g).toReal * B) := by
  have h := (cost_bounds (finrank ℝ V) (finrank ℝ W)).2.2.2.2.2
  exact (multiplier C₀ β hm hg hw hv).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg β))
      ENNReal.toReal_nonneg) hv.nonneg)

theorem bulk_product {s : ℝ} {M : ℝ≥0∞}
    {f : Time s × X → W} {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}
    (n : ℕ) (C₀ : Cutoff) (D : W →L[ℝ] E)
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hf : AEStronglyMeasurable f ((intervalMeasure s).prod volume))
    (hv : ∀ᵐ t ∂intervalMeasure s, MemLp (fun x => f (t,x)) 2 volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, Multiplier.size (fun x => m (t,x)) (g t) ≤ M) :
    Xq C₀ .two (fun z => D (m z • f z)) ≤
      ENNReal.ofReal (cost n (finrank ℝ W)) * ‖D‖ₑ * M * Xq C₀ .two f := by
  refine (bulk_map_Xq C₀ D hmj hm hf hv hg hw hM).trans ?_
  have hh := ENNReal.ofReal_le_ofReal (cost_bounds n (finrank ℝ W)).2.2.2.1
  exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hh _) _) _

end Curvature.Optical.Massive.Arrays
