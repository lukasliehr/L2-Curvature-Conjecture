import Curvature.Weighted.Elliptic.Hilbert
import Curvature.Weighted.Elliptic.Euclidean.Low
import Curvature.Weighted.Products.Localize

/-!
# Weighted bounds for each partition member

For `st:fm016-3:low-derivatives`, the core terms have support in
the ball of radius two. On this ball the weight factor of every
derivative through order two is at most three in the prescribed
weight range.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

def pieceCost : ℝ≥0∞ := 1 + jetCount 2 * 3

theorem pieceCost_finite : pieceCost < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨by finiteness,
    ENNReal.mul_lt_top (jetCount_lt_top 2) (by finiteness)⟩

namespace CoreAtlas
variable (A : CoreAtlas M) {δ : ℝ} {u : M → ℝ}

theorem piece_le (u : M → ℝ) (δ : ℝ) (q : A.Index) :
    A.pieceSq 2 δ q (A.scalarPiece u q) ≤ A.scalarNorm 2 δ u ^ 2 := by
  rw [scalarNorm,A.partitionNorm_sq,partitionSq]
  exact Finset.single_le_sum (f := fun i => A.pieceSq 2 δ i (A.scalarPiece u i))
    (fun _ _ => zero_le) (Finset.mem_univ q)

theorem core_off (u : M → ℝ) (j : Fin A.nc) (x : X) (hx : 2 < ‖x‖) :
    A.scalarPiece u (.inr j) x = 0 := by
  apply A.piece_off
  rintro ⟨p,hp,rfl⟩
  have ht : A.chart (.inr j) p ∈ Metric.ball 0 2 := (A.core_support j hp).2
  rw [Metric.mem_ball,dist_zero_right] at ht
  exact hx.not_ge ht.le

theorem core_derivative_bound (hd : -1/2 ≤ δ) (hu : LocalScalar 2 u)
    (j : Fin A.nc) (α : JetIndex 2) :
    eLpNorm (weightedPartial ⊤ δ α.val (A.scalarPiece u (.inr j))) 2 (vol ⊤)
      ≤ 3 * A.scalarNorm 2 δ u := by
  let z := A.scalarPiece u (.inr j)
  have hz := A.scalarPiece_local hu (.inr j)
  have ha := mem_indices.mp α.property
  have hzero := hz.vanish (V := exterior 2) le_top
    ((ae_restrict_mem (exterior 2).isOpen.measurableSet).mono fun x hx => A.core_off u j x hx) ha
  have he : ∀ᵐ x ∂vol ⊤, ‖weightedPartial ⊤ δ α.val z x‖ ≤ 3 * ‖derivative ⊤ α.val z x‖ := by
    rw [vol_top]
    filter_upwards [(ae_restrict_iff' (exterior 2).isOpen.measurableSet).mp hzero] with x hx
    rw [weightedPartial,norm_smul,Real.norm_of_nonneg (factor_pos _ _ _).le]
    rcases le_or_gt ‖x‖ 2 with h|h
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hd' : exponent δ α.val ≤ 1 := by
        have ha' : (degree α.val : ℝ) ≤ 2 := by exact_mod_cast ha
        unfold exponent
        linarith
      refine (Real.rpow_le_rpow_of_exponent_le (weight_ge_one x) hd').trans ?_
      rw [Real.rpow_one,weight]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [norm_nonneg x]⟩
    · have h₀ : derivative ⊤ α.val z x = 0 := hx h
      rw [h₀,norm_zero,mul_zero,mul_zero]
  have h₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2
  rw [ENNReal.ofReal_ofNat] at h₁
  refine h₁.trans (mul_le_mul_right ?_ _)
  apply le_of_sq_eNorm
  have hb : coreSq 2 z ≤ A.scalarNorm 2 δ u ^ 2 := A.piece_le u δ (.inr j)
  refine le_trans ?_ ((core_unweighted 2 z).trans hb)
  exact Finset.single_le_sum
    (f := fun a : JetIndex 2 => eLpNorm (derivative ⊤ a.val z) 2 (vol ⊤) ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ α)

theorem piece_bound (hd : -1/2 ≤ δ) (hu : LocalScalar 2 u) (q : A.Index) :
    weightedNorm ⊤ 2 δ (A.scalarPiece u q) ≤ pieceCost * A.scalarNorm 2 δ u := by
  cases q with
  | inl i =>
    refine le_trans (b := A.scalarNorm 2 δ u) ?_
      (le_mul_of_one_le_left zero_le (le_self_add : 1 ≤ pieceCost))
    apply le_of_sq_eNorm
    rw [weightedNorm_sq]
    exact A.piece_le u δ (.inl i)
  | inr j =>
    refine (weightedNorm_le_of_partials (A.core_derivative_bound hd hu j)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _

theorem piece_weighted (hd : -1/2 ≤ δ) (hu : A.MemScalar 2 δ u) (q : A.Index) :
    MemWeighted ⊤ 2 δ (A.scalarPiece u q) :=
  ⟨A.scalarPiece_local hu.1 q,(A.piece_bound hd hu.1 q).trans_lt
    (ENNReal.mul_lt_top pieceCost_finite hu.2)⟩

theorem piece_estimates (hd : δ ∈ Ico (-1/2:ℝ) 0) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {u}, A.MemScalar 2 δ u → ∀ q, ∃ z, Continuous z ∧ z =ᵐ[volume] A.scalarPiece u q ∧
      (∀ x, ENNReal.ofReal (weight x ^ (-δ)) * ‖z x‖ₑ ≤ C * A.scalarNorm 2 δ u) ∧
      ∀ p ∈ ({3,4} : Set ℝ≥0∞),
        eLpNorm (gradient ⊤ (A.scalarPiece u q)) p volume ≤ C * A.scalarNorm 2 δ u := by
  obtain ⟨C,hC,h⟩ := euclidean_low hd
  refine ⟨C * pieceCost,ENNReal.mul_lt_top hC pieceCost_finite,fun {u} hu q => ?_⟩
  obtain ⟨z,hz,he,hb,hp⟩ := h (A.piece_weighted hd.1 hu q)
  have hq := mul_le_mul_right (A.piece_bound hd.1 hu.1 q) C
  rw [← mul_assoc] at hq
  exact ⟨z,hz,he,fun x => (hb x).trans hq,fun p h' => (hp p h').trans hq⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
