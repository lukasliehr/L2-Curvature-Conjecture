import Curvature.Weighted.Elliptic.Conjugation.Growth
import Curvature.Weighted.Elliptic.Hilbert

/-!
# Single multi-index bounds for chart multiplication

Use the weight one on cores. Its derivative slots are controlled by
the core Fourier norm because every multinomial coefficient is a
positive integer.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Mixed (derivs subindices mem_subindices binomial)
open Sobolev (axis)

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {p δ γ : ℝ} (P : Profile p)
    {α β : Weighted.Index} {u : M → ℝ}

def load (q : A.Index) (δ : ℝ) (α : Weighted.Index) (x : X) :=
  A.coordinateWeight q x ^ exponent δ α

def slot (q : A.Index) (δ : ℝ) (α : Weighted.Index) (u : M → ℝ) (x : X) :=
  A.load q δ α x * derivative ⊤ α (A.scalarPiece u q) x

theorem slot_end (i : Fin A.ne) (δ : ℝ) (α : Weighted.Index) (u : M → ℝ) :
    A.slot (.inl i) δ α u = weightedPartial ⊤ δ α (A.scalarPiece u (.inl i)) := rfl

theorem slot_core (j : Fin A.nc) (δ : ℝ) (α : Weighted.Index) (u : M → ℝ) :
    A.slot (.inr j) δ α u = derivative ⊤ α (A.scalarPiece u (.inr j)) := by
  funext x
  simp [slot,load,coordinateWeight]

theorem slot_measurable (hu : LocalScalar s u) (q : A.Index) (δ : ℝ) (ha : degree α ≤ s) :
    AEStronglyMeasurable (A.slot q δ α u) volume := by
  have hc : Continuous (A.load q δ α) := (A.coordinateWeight_continuous q).rpow_const
    fun x => Or.inl (A.coordinateWeight_pos q x).ne'
  have hm := ((A.scalarPiece_local hu q).partial_local ha).aestronglyMeasurable
  rw [vol_top] at hm
  exact hc.aestronglyMeasurable.mul hm

private theorem unweightedSlot (z : X → ℝ) (a : JetIndex s) :
    eLpNorm (derivative ⊤ a.val z) 2 volume ^ 2 ≤ unweightedSq ⊤ s z := by
  rw [unweightedSq,vol_top]
  exact Finset.single_le_sum (f := fun b : JetIndex s =>
    eLpNorm (derivative ⊤ b.val z) 2 volume ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ a)

theorem slot_bound (q : A.Index) (δ : ℝ) (ha : degree α ≤ s) (u : M → ℝ) :
    eLpNorm (A.slot q δ α u) 2 volume ≤ A.scalarNorm s δ u := by
  apply le_of_sq_eNorm
  rw [scalarNorm,A.partitionNorm_sq,partitionSq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    A.pieceSq s δ i (A.scalarPiece u i)) (fun _ _ => zero_le) (Finset.mem_univ q))
  cases q with
  | inl i =>
    rw [A.slot_end]
    change _ ≤ normSq ⊤ s δ _
    rw [← weightedNorm_sq]
    have h := partial_le_weightedNorm (A.scalarPiece u (.inl i)) δ ⊤ ha
    rw [vol_top] at h
    exact pow_le_pow_left₀ zero_le h _
  | inr j =>
    rw [A.slot_core]
    refine le_trans ?_ (core_unweighted s (A.scalarPiece u (.inr j)))
    exact unweightedSlot _ (⟨α,mem_indices.mpr ha⟩ : JetIndex s)

def localCoeff (q : A.Index) (α : Weighted.Index) (x : X) :=
  A.coordinateWeight q x ^ degree α / A.coordinateWeight q x ^ p *
    derivs axis α (A.factorFn P ∘ (A.chart q).symm) x

def maxCoeff (q : A.Index) :=
  ∑ α : JetIndex 2, ENNReal.ofReal ((A.growth P q α.val (mem_indices.mp α.property)).choose)

theorem maxCoeff_finite (q : A.Index) : A.maxCoeff P q < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem coeff_bound (q : A.Index) (a : JetIndex 2) {x : X}
    (hx : x ∈ A.chart q '' tsupport (A.ζ q)) :
    ‖A.localCoeff P q a.val x‖ₑ ≤ A.maxCoeff P q := by
  have hp := Real.rpow_pos_of_pos (A.coordinateWeight_pos q x) p
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun b : JetIndex 2 => ENNReal.ofReal
      ((A.growth P q b.val (mem_indices.mp b.property)).choose))
    (fun _ _ => zero_le) (Finset.mem_univ a))
  rw [← ofReal_norm,Real.norm_eq_abs,localCoeff,abs_mul,abs_of_pos
    (div_pos (pow_pos (A.coordinateWeight_pos _ _) _) hp),div_mul_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr
    ((A.growth P q a.val (mem_indices.mp a.property)).choose_spec.2 x hx))

theorem load_split (hγ : γ = δ + p) (q : A.Index) (h : β ≤ α) (x : X) :
    A.load q γ α x = (A.coordinateWeight q x ^ degree (α-β) / A.coordinateWeight q x ^ p) *
      A.load q δ β x := by
  have he : degree (α-β) + degree β = degree α := by
    rw [degree,degree,degree,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
  rw [load,load,← Real.rpow_natCast,← Real.rpow_sub (A.coordinateWeight_pos q x),
    ← Real.rpow_add (A.coordinateWeight_pos q x)]
  congr 1
  unfold exponent
  rw [hγ,← he,Nat.cast_add]
  ring

theorem local_mul (hu : LocalScalar s u) : LocalScalar s (A.factorFn P * u) := by
  intro c hc
  exact (hu c hc).mul_smooth (contMDiffOn_iff_contDiffOn.mp
    ((A.smooth_factorFn P).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)))

end CoreAtlas
end Curvature.Weighted.Elliptic
