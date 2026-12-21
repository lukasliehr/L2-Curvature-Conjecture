import Curvature.Einstein.EndWaves.Flux.Current

/-!
# Uniform divergence bounds on end-wave slices

Part 1, `st:fe001-1:waves`, Step 4. We use twice the inner product
bounded by the sum of the squares. Both terms are controlled by the
single uniform Sobolev bound through order p.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.EndWaves.Flux

open Iteration (Domain jets)
open Reduction (State E)
open Weighted (JetIndex)
open Iteration.Commutator (forcing high Control Slice)
open GraphFlux (square_integrable square_norm)

variable {a t M : ℝ} {p : ℕ} {G : Iteration.Field E} {U : Iteration.Field State}
    {C : Weighted.Index → ℝ}

/-- The constants simultaneously cover all slices with the order-two bound. -/
def Forces (p : ℕ) (M : ℝ) (C : Weighted.Index → ℝ) : Prop :=
  (∀ α, 0 ≤ C α) ∧ ∀ α ∈ Sobolev.indices 3 p, ∀ W : Slice filled,
    Control p M W → eLpNorm (forcing α W) 2 volume ≤ ENNReal.ofReal (C α * high p W)

theorem forces (hp : 2 ≤ p) (hM : 1 ≤ M) : ∃ C, Forces p M C :=
  Iteration.Commutator.constants filled hp hM

def error (M c : ℝ) := 1 + change M + (2*c)^2

private theorem divergence_integral {F W : Domain → State} {c : ℝ} {D : Domain → ℝ}
    (hM : 1 ≤ M) (hW : MemLp W 2 volume) (hW' : lpNorm W 2 volume ≤ M)
    (hF : MemLp F 2 volume) (hF' : lpNorm F 2 volume ≤ (2*c)*M)
    (hd : Continuous D)
    (he : ∀ x, ‖D x‖ ≤ (1 + change M) * ‖W x‖^2 + ‖F x‖^2) :
    Integrable D ∧ lpNorm D 1 volume ≤ error M c * M^2 := by
  have hw := (square_integrable hW).const_mul (1 + change M)
  have hf := square_integrable hF
  have hi := (hw.add hf).mono' hd.aestronglyMeasurable (.of_forall he)
  refine ⟨hi, ?_⟩
  rw [lpNorm_one_eq_integral_norm hi.1]
  refine (integral_mono hi.norm (hw.add hf) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hw hf, integral_const_mul, ← square_norm hW, ← square_norm hF,
    error, add_mul _ _ (M^2), ← mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hW' 2)
    (add_nonneg zero_le_one (change_nonneg hM))) (pow_le_pow_left₀ lpNorm_nonneg hF' 2)

namespace Data

variable (h : Data a M p G U)
include h

theorem jet_bound (ht : t ∈ Ioo (-(2*a)) (2*a)) (α : JetIndex p) :
    MemLp (jets α.val U t) 2 volume ∧ lpNorm (jets α.val U t) 2 volume ≤ M := by
  have ht' := Ioo_subset_Icc_self ht
  have hj := h.curve.memLp_jet α.val ht'
  obtain ⟨hz,he⟩ := norm_Z (h.curve.smooth ht') (h.curve.memSobolev p ht')
  refine ⟨hj, ?_⟩
  have hh : eLpNorm (jets α.val U t) 2 volume ≤ eLpNorm (Z p (U t)) 2 volume :=
    eLpNorm_mono fun x => PiLp.norm_apply_le (Z p (U t) x) α
  rw [← toReal_eLpNorm hj.1]
  exact (ENNReal.toReal_mono hz.2.ne hh).trans
    ((toReal_eLpNorm hz.1).le.trans (he.le.trans (h.bound t ht')))

theorem force_bound (hc : Forces p M C) (ht : t ∈ Ioo (-(2*a)) (2*a)) (α : JetIndex p) :
    MemLp (forcing α.val (h.slice ht)) 2 volume ∧
    lpNorm (forcing α.val (h.slice ht)) 2 volume ≤ (2*C α.val)*M := by
  have hm := Iteration.Commutator.forcing_memLp (h.control ht) h.order h.one_le α.property
  have H := hc.2 α.val α.property _ (h.control ht)
  have hb : high p (h.slice ht) ≤ M + M := add_le_add
    (h.bound _ (Ioo_subset_Icc_self ht)) (h.bound _ (Ioo_subset_Icc_self ht))
  refine ⟨hm, ?_⟩
  rw [← toReal_eLpNorm hm.1]
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (hc.1 _) (Iteration.Commutator.high_nonneg p _)) H).trans ?_
  exact (mul_le_mul_of_nonneg_left hb (hc.1 _)).trans_eq (by ring)

theorem slice_bound (hc : Forces p M C) (ht : t ∈ Icc (-a) a) (α : JetIndex p) :
    let Y := Function.uncurry (jets α.val U)
    let D := fun x => GraphFlux.divergence (component G Y 0) (momentum G Y) (t,x)
    Integrable D ∧ lpNorm D 1 volume ≤ error M (C α.val) * M^2 := by
  intro Y D
  have ht' := (h.mem ht 0).1
  obtain ⟨hw,hw'⟩ := h.jet_bound ht' α
  obtain ⟨hf,hf'⟩ := h.force_bound hc ht' α
  have hd : Continuous D := (h.current (h.jet_smooth α.val)).divergence_continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (h.mem ht)
  exact divergence_integral h.one_le hw hw' hf hf' hd (h.divergence_bound α.val ht')

theorem coercive (Y : Point → State) (ht : t ∈ Icc (-a) a) (x : Domain) :
    (1/8) * ‖Y (t,x)‖^2 ≤ component G Y 0 (t,x) := by
  have hz := h.values (t,x) (h.mem ht x)
  simp only [Reduction.region, Set.mem_preimage, filled, Filled.region] at hz
  have hb := (StateEquation.blocks (by norm_num : (1:ℝ) ≤ 4) hz).2.2 (Y (t,x))
  rw [show (2*(4:ℝ))⁻¹ = 1/8 by norm_num] at hb
  exact hb

theorem estimate (hc : Forces p M C) (α : JetIndex p) :
    let Y := Function.uncurry (jets α.val U)
    GraphFlux.Estimate a (strip a) (component G Y 0) (momentum G Y) Y (fun _ => M)
      (1/8) (operator 0) slopeBound (error M (C α.val)) := by
  intro Y
  have hm := zero_le_one.trans h.one_le
  have he : 0 ≤ error M (C α.val) :=
    add_nonneg (add_nonneg zero_le_one (change_nonneg h.one_le)) (sq_nonneg _)
  refine ⟨h.current (h.jet_smooth α.val), by norm_num, zero_le_one.trans (one_le_operator _),
    slope_pos.le, he, (h.jet_smooth α.val).continuousOn, continuousOn_const, fun _ _ => hm, fun _ => h.coercive Y,
    fun _ ht x => (le_abs_self _).trans (h.component_bound (h.mem ht x) Y 0),
    fun _ ht x => h.momentum_bound (h.mem ht x) Y, fun _ ht => (h.jet_bound (h.mem ht 0).1 α).1,
    fun _ ht => (h.jet_bound (h.mem ht 0).1 α).2, fun _ ht => (h.slice_bound hc ht α).1,
    fun _ ht => (h.slice_bound hc ht α).2⟩

end Data
end Curvature.Einstein.EndWaves.Flux
