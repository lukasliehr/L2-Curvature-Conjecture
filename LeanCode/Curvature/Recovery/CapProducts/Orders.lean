import Curvature.Recovery.CapProducts.InductionStep

/-!
# The induction over the orders at a cap

Preparation for Proposition `st:a25-cap-data:scalar`. The low bounds (a) start the induction with
the constant `L`, and each further order uses the constant of the preceding ones. All constants are
chosen before the cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open Connection (Setting)

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH : ℝ}

/-- The order zero, from (a) and `η ≤ D₀`. -/
theorem order_zero (h : CapSetting P B η L CS CH) (s : P.J) :
    P.slab.orderedSize B 0 s ≤ ENNReal.ofReal L * P.slab.geometricSize η 0 s ∧
      P.slab.leaves.slice 2 (jet C (0 + 1) (timeArray C)) s ≤
        ENNReal.ofReal (L * η) * P.slab.geometricSize η 0 s := by
  have hL : 0 ≤ L := zero_le_one.trans h.one_le
  have hη : 0 ≤ η := h.positive.le
  constructor
  · refine (le_add_self.trans (h.low s)).trans ?_
    rw [ENNReal.ofReal_mul hL]
    exact mul_le_mul_right (eta_le_geometricSize η 0 s) _
  · rw [slice_jet_grad,slice_jet_zero]
    refine (h.low_grad s).trans ?_
    rw [pow_two,← mul_assoc,ENNReal.ofReal_mul (mul_nonneg hL hη)]
    exact mul_le_mul_right (eta_le_geometricSize η 0 s) _

end Cap

/-- For every `m` and `C₀, L, C_S, C_H ≥ 1` there is a constant `K ≥ L` depending only on these
parameters with `n_i ≤ K D_i` and `‖d^(i+1) A₀‖₂ ≤ K η D_i` for all `i ≤ m` on every cap with finite
sizes `D_i` and `D₀ ≤ C₀ η`. -/
theorem orders_through (m : ℕ) (C₀ L CS CH : ℝ) (h₀ : 1 ≤ C₀) (hL : 1 ≤ L) (hS : 1 ≤ CS)
    (hH : 1 ≤ CH) : ∃ K : ℝ, 1 ≤ K ∧ L ≤ K ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J, P.slab.geometricSize η m s < ⊤ →
      P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η) → ∀ i ≤ m,
      P.slab.orderedSize B i s ≤ ENNReal.ofReal K * P.slab.geometricSize η i s ∧
        P.slab.leaves.slice 2 (jet C (i + 1) (timeArray C)) s ≤
          ENNReal.ofReal (K * η) * P.slab.geometricSize η i s := by
  induction m with
  | zero =>
    refine ⟨L,hL,le_rfl,?_⟩
    intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η h s _ _ i hi
    obtain rfl := Nat.le_zero.mp hi
    exact order_zero h s
  | succ m ih =>
    obtain ⟨K,hK,hLK,hi⟩ := ih
    obtain ⟨c,-,hc⟩ := induction_step.{u,v,w} (m + 1) (Nat.succ_pos m) K C₀ L CS CH hK h₀ hS hH hLK
    refine ⟨max K c,hK.trans (le_max_left K c),hLK.trans (le_max_left K c),?_⟩
    intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η h s hf hz i hm
    have hlow := hi h s ((geometricSize_mono η s m.le_succ).trans_lt hf) hz
    have hmono {k : ℝ} (hk : k ≤ max K c) {x y : ℝ≥0∞} {j : ℕ}
        (hb : x ≤ ENNReal.ofReal k * P.slab.geometricSize η j s ∧
          y ≤ ENNReal.ofReal (k * η) * P.slab.geometricSize η j s) :
        x ≤ ENNReal.ofReal (max K c) * P.slab.geometricSize η j s ∧
          y ≤ ENNReal.ofReal (max K c * η) * P.slab.geometricSize η j s :=
      ⟨hb.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hk) _),
        hb.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hk h.positive.le)) _)⟩
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · exact hmono (le_max_left K c) (hlow i (Nat.lt_succ_iff.mp hm))
    · exact hmono (le_max_right K c) (hc h s hf hz fun i hi => hlow i (Nat.lt_succ_iff.mp hi))

end Curvature.Recovery.CapProducts
