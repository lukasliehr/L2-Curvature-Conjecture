import Curvature.Terminal.Conversion.Entries
import Curvature.DivCurl.Recovery.Restrict.Equation

/-!
# Derivatives of the ambient jets in the slice frame

Step 1 of `st:terminal-all:conversion`. The frame consists of the unit
normal and the coordinate vectors. A tangential derivative of an entry of
the `q`-th ambient jet is the next entry plus corrections in all slots.
The slot expressions make every correction a sum of products of degree
`q+3` with at least two factors.
-/

open Filter Module Set IsManifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Conversion

open Harmonic (X metricMatrix)
open Calculus.ProductDerivative (Index Expression HasExpansion Data ordered step)
open Harmonic.ExteriorChart.Orders (secondBase second_expansion connection connection_expansion)
open DivCurl (TimeOrientation MaximalVacuum)
open DivCurl.MaximalVacuum (slotNormals freeIndices slotEmbedding_free)
open DivCurl.Recovery.Commute (inv prod_nil)
open Tensor.WeightedContractions (slotOrder)
open RicciCoordinates (part)
open Atlas (coordinateBasis)
local notation "I" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

section Syntax

variable (q : ℕ) (w : Fin (4+q) → Slot) (i : Index)

/-- The entry of the `q`-th ambient jet at a word of slots. -/
def lower : Expression := total (Slots.slots q (slotNormals w)) (freeIndices w)

theorem lower_mixed : Mixed (q+2) 1 (lower q w) := total_mixed (by omega) _ _

/-- The part of the correction that inserts or removes a normal. -/
def normalSlot (l : Fin (4+q)) : Expression :=
  Sum.elim (fun _ => ∑ b : Index, ∑ c : Index,
      Calculus.ProductDerivative.coefficient (MvPolynomial.X (b,c)) *
        (secondBase i c * lower q (Function.update w l b.succ)))
    (fun m => secondBase i (freeIndices w m) * lower q (Function.update w l 0))
    ((slotOrder (slotNormals w)).symm l)

def spatialSlot (l : Fin (4+q-(slotNormals w).card)) : Expression :=
  ∑ m : Index, connection m i (freeIndices w l) *
    total (Slots.slots q (slotNormals w)) (Function.update (freeIndices w) l m)

def correction : Expression := ∑ l, spatialSlot q w i l + -∑ l, normalSlot q w i l

theorem correction_mixed : Mixed (q+3) 2 (correction q w i) := by
  have hd : 1+(q+2) = q+3 := by omega
  have hs (l) : Mixed (q+3) 2 (secondBase i l * lower q w) :=
    ((Mixed.base (second_expansion _ _)).mul (lower_mixed q w)).cast hd
  refine (Mixed.sum fun l => Mixed.sum fun m =>
    ((Mixed.base (connection_expansion _ _ _)).mul
      (total_mixed (by omega) _ _)).cast hd).add (Mixed.sum fun l => ?_).neg
  unfold normalSlot
  cases (slotOrder (slotNormals w)).symm l with
  | inl m =>
    refine Mixed.sum fun b => Mixed.sum fun c => ?_
    exact ((Mixed.base (HasExpansion.coefficient _)).mul (((Mixed.base (second_expansion i c)).mul
      (lower_mixed q (Function.update w l b.succ))).cast hd)).cast (zero_add _)
  | inr m =>
    exact ((Mixed.base (second_expansion _ _)).mul (lower_mixed q _)).cast hd

end Syntax

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph M X) (q : ℕ) (w : Fin (4+q) → Slot)

local notation "G₀" => metric (g := g) (j := j) χ
local notation "K₀" => second h χ

/-- Entries of the ambient jet in the frame `(T,∂₁,∂₂,∂₃)`. -/
def frameEntry (x : X) : ℝ :=
  Tensor.inChart B χ (h.U q (slotNormals w)) Fin.elim0 (freeIndices w) x

variable {χ} (hc : χ ∈ maximalAtlas I ∞ M)
include hc

theorem frameEntry_smooth : ContDiffOn ℝ ∞ (frameEntry h χ q w) χ.target := by
  simpa only [preimage_univ,inter_univ] using!
    h.U_regular B q (slotNormals w) χ hc Fin.elim0 (freeIndices w)

variable {p : M} (hp : p ∈ χ.source)
include hp

theorem frameEntry_jet : frameEntry h χ q w (χ p) =
    h.slotJet q w [] ⟨p,coordinateBasis hc hp B⟩ :=
  Tensor.inChart_apply B hc hp _ _ _

theorem frameEntry_apply :
    letI := tangent_finite J (j p)
    frameEntry h χ q w (χ p) = Tensor.covariantEquiv _ _ (h.W q p)
      (chartFrame (j := j) (T := T) hc hp ∘ w) :=
  (frameEntry_jet h q w hc hp).trans (h.slotJet_nil q w p _)

theorem contraction_entry (τ : Finset (Fin (4+q))) (v : Fin (4+q-τ.card) → Index) :
    Tensor.inChart B χ (h.U q τ) Fin.elim0 v (χ p) = total (Slots.slots q τ) v G₀ K₀ (χ p) := by
  rw [Tensor.inChart_apply B hc hp,← Slots.slots_value q τ h]
  exact total_apply h.spatial hc (h.k_smooth B) hp _ _

theorem frameEntry_lower : frameEntry h χ q w (χ p) = lower q w G₀ K₀ (χ p) :=
  contraction_entry h q hc hp _ _

theorem inverse_value (b c : Index) :
    inv h.spatial b c ⟨p,coordinateBasis hc hp B⟩ = (G₀ (χ p))⁻¹ b c := by
  rw [← System.inverse_gram hc hp h.spatial]
  rw [inv,DivCurl.Recovery.Commute.entry,SmoothMetric.inverseTensorField]
  dsimp only
  rw [Tensor.inverseTensor_components _ _ _ (h.spatial.symm p)]
  rfl

theorem normalSlot_apply (i : Index) (l : Fin (4+q)) :
    h.oldSlot q (slotNormals w) (freeIndices w) i l [] ⟨p,coordinateBasis hc hp B⟩ =
      normalSlot q w i l G₀ K₀ (χ p) := by
  have hs (a b : Index) : h.secondJet a b [] ⟨p,coordinateBasis hc hp B⟩ =
      secondBase a b G₀ K₀ (χ p) :=
    (h.secondJet_nil a b p _).trans (System.second_entry hc hp a b).symm
  have hl (w) : h.slotJet q w [] ⟨p,coordinateBasis hc hp B⟩ = lower q w G₀ K₀ (χ p) :=
    (frameEntry_jet h q w hc hp).symm.trans (frameEntry_lower h q w hc hp)
  rw [MaximalVacuum.oldSlot,normalSlot,slotEmbedding_free]
  cases (slotOrder (slotNormals w)).symm l with
  | inl m =>
    simp only [Sum.elim_inl,prod_nil,hs,hl,inverse_value h hc hp,Finset.sum_apply,Pi.mul_apply]
    simp only [Calculus.ProductDerivative.coefficient,MvPolynomial.eval_X]
  | inr m => simp only [Sum.elim_inr,prod_nil,hs,hl,Pi.mul_apply]

/-- The derivative in the slice frame. -/
theorem frame_step (i : Index) : part i (frameEntry h χ q w) (χ p) =
    frameEntry h χ (q+1) (Fin.cons i.succ w) (χ p) + correction q w i G₀ K₀ (χ p) := by
  have h₁ := chart_step h.spatial hc (h.U_regular B q (slotNormals w)) hp
    (Fin.cons i (freeIndices w))
  have h₂ := h.restrict_equation q (slotNormals w) (freeIndices w) i []
    ⟨p,coordinateBasis hc hp B⟩
  have h₃ : Tensor.inChart B χ (Tensor.covariantDerivative B h.spatial.toSmoothMetric
      (h.U q (slotNormals w))) Fin.elim0 (Fin.cons i (freeIndices w)) (χ p) =
      h.slotJet (q+1) (Fin.cons i.succ w) [] ⟨p,coordinateBasis hc hp B⟩ -
        ∑ l, h.oldSlot q (slotNormals w) (freeIndices w) i l []
          ⟨p,coordinateBasis hc hp B⟩ := by
    rw [slotEmbedding_free] at h₂
    refine Eq.trans ?_ h₂
    rw [Tensor.inChart_apply B hc hp]
    refine congrArg (fun F => Tensor.components (coordinateBasis hc hp B) 0 _ F
      (Fin.elim0,Fin.cons i (freeIndices w))) ?_
    exact (congrFun (h.spatial.covJets_succ (h.U_regular B q (slotNormals w)).coarea 0) p).symm
  rw [h₃,← frameEntry_jet h (q+1) _ hc hp,Fin.tail_cons,Fin.cons_zero] at h₁
  simp only [normalSlot_apply h q w hc hp,contraction_entry h q hc hp] at h₁
  have hv : correction q w i G₀ K₀ (χ p) =
      ∑ l, ∑ m, RicciCoordinates.Γ G₀ m i (freeIndices w l) (χ p) *
        total (Slots.slots q (slotNormals w)) (Function.update (freeIndices w) l m) G₀ K₀ (χ p) -
      ∑ l, normalSlot q w i l G₀ K₀ (χ p) := by
    simp only [correction,spatialSlot,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.mul_apply,
      connection,sub_eq_add_neg]
  rw [hv]
  change _ = part i (frameEntry h χ q w) (χ p) - _ at h₁
  linear_combination -h₁

end Curvature.Terminal.Conversion
