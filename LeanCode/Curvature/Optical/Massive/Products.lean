import Curvature.Optical.Massive.Sobolev
import Curvature.Optical.Massive.Products.Heat
import Curvature.Optical.Massive.Products.Multiplier
import Curvature.Optical.Massive.Arrays

/-!
# Products on small slices and their time families

Lemma 76.14 (`st:a16-massive:products`). The smallness threshold is
part of the small-slice structure. A finite family of types may contain
different ambient sums, with different dimensions and projections.
Take the common constants before choosing the slices or the maps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Products

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs)

variable {ι : Type*} [Fintype ι]

theorem finite_upper (f : ι → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, f i ≤ B := by
  refine ⟨1 + ∑ i, |f i|,le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _),fun i => ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

/-- The order-independent costs for the heat, Sobolev product and
multiplier estimates and the order-dependent costs for comparison and
the geometric series. The indices can be repeated or the family empty. -/
theorem common (C₀ : ℝ) (P : Heat.Profiles) (rank n m : ι → ℕ)
    {κ τ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (τ i)]
    (p q : ∀ i, κ i → ℕ) (u v : ∀ i, τ i → ℕ) :
    (∃ C : ℝ, 1 ≤ C ∧ Sharp.ProductEnvelope.cost ≤ C ∧ ∀ i,
      heatCost C₀ (rank i) P ≤ C ∧ Arrays.cost (n i) (m i) ≤ C ∧
        productCost (4*C₀) (n i) (p i) (q i) (u i) (v i) ≤ C) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∃ C : ℝ, 1 ≤ C ∧ (0 < s → Arrays.bulkCost s ≤ C) ∧
      ∀ i, bound (4*C₀) (p i) (q i) s ≤ C ∧ bound (4*C₀) (u i) (v i) s ≤ C := by
  constructor
  · obtain ⟨B,hB,h⟩ := finite_upper fun i => max (heatCost C₀ (rank i) P)
      (max (Arrays.cost (n i) (m i)) (productCost (4*C₀) (n i) (p i) (q i) (u i) (v i)))
    refine ⟨max B Sharp.ProductEnvelope.cost,hB.trans (le_max_left _ _),le_max_right _ _,fun i => ?_⟩
    exact (by simpa only [max_le_iff] using (h i).trans (le_max_left B Sharp.ProductEnvelope.cost))
  · intro s _
    obtain ⟨B,hB,h⟩ := finite_upper fun i =>
      max (bound (4*C₀) (p i) (q i) s) (bound (4*C₀) (u i) (v i) s)
    exact ⟨max B (Arrays.bulkCost s),hB.trans (le_max_left _ _),fun _ => le_max_right _ _,
      fun i => max_le_iff.mp ((h i).trans (le_max_left _ _))⟩

theorem scalar (C : Cutoff) {a : ℝ} (ha : a ∈ Icc (1/2:ℝ) 1) :
    (∀ (u : RealH a) (v : RealH 1), ∃ w : RealH (a/2),
      ⇑(Hs.realPhysical (by linarith [ha.1]) w) =ᵐ[volume]
        (fun x => Hs.realPhysical (by linarith [ha.1]) u x * Hs.realPhysical zero_le_one v x) ∧
      ‖w‖ ≤ Sharp.ProductEnvelope.cost * ‖u‖ * ‖v‖) ∧
    ∀ (u : Hs a 2 ℂ) (v : Hs 1 2 ℂ), ∃ w : Hs (a/2) 2 ℂ,
      ⇑(Hs.physical (by linarith [ha.1]) w) =ᵐ[volume]
        (fun x => Hs.physical (by linarith [ha.1]) u x * Hs.physical zero_le_one v x) ∧
      ‖w‖ ≤ Sharp.ProductEnvelope.cost * ‖u‖ * ‖v‖ := by
  have hb : (1:ℝ) ∈ Icc (1/2:ℝ) 1 := by constructor <;> norm_num
  have hr : a/2 = (a-1/2)/2 + (1-1/2)/2 := by ring
  exact ⟨Sharp.ProductEnvelope.real_product C ha hb hr,
    Sharp.ProductEnvelope.product C ha hb hr⟩

end Curvature.Optical.Massive.Products
