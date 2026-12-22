import Curvature.Exterior.GraphJets.Model
import Curvature.Exterior.GraphJets.Coefficients
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Model fields evaluated on the graph

For `st:fd094-1:graph-jets`, the value of the graph is bounded by the
model cylinder, while its positive height derivatives are exactly those
of the height defect. The same order of the graph jet suffices for
the metric and for its first spacetime derivative restricted to the graph.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets.Model

open Einstein (X SpatialVector point eta)
open Einstein.CanonicalData (sliceIn)
open Interior (O)
open Optical.JetProducts (jet jet_le term composition)
open Sobolev (axis)

variable {p : Parameters} {η τ M H t K L : ℝ} {f : Fields} {j m : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem height (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))
    (hu : jet m (u d Y t) z ≤ K) :
    jet m (d.height Y t) z ≤ max τ K := by
  refine jet_le fun k hk => ?_
  cases k with
  | zero =>
    have hv : d.height Y t z ∈ Icc 0 τ := (d.graph_target h.inverse ht hz).1
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg hv.1]
    exact hv.2.trans (le_max_left _ _)
  | succ k =>
    have he := (term (u := u d Y t) (x := z) hk).trans hu
    have hh : fderiv ℝ (u d Y t) = fderiv ℝ (d.height Y t) :=
      funext fun _ => derivative_u d Y t _
    rw [← norm_iteratedFDeriv_fderiv,hh,norm_iteratedFDeriv_fderiv] at he
    exact he.trans (le_max_right _ _)

private theorem norm_slice (v : SpatialVector) : ‖sliceIn v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Einstein.CanonicalData.sliceIn_apply,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp

theorem graph (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))
    (hu : jet m (u d Y t) z ≤ K) :
    jet m (d.graph Y t) z ≤ max τ K + 1 := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis (0:Fin 4))
  have hs : ∀ a, ‖T a‖ ≤ ‖a‖ := by
    intro a
    change ‖a • axis (0:Fin 4)‖ ≤ _
    rw [norm_smul,Sobolev.norm_axis,mul_one]
  have hc := (d.height_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hd : d.graph Y t = T ∘ d.height Y t + ⇑sliceIn := by
    funext w
    change point (d.height Y t w) w = d.height Y t w • axis 0 + sliceIn w
    rw [Einstein.CanonicalData.sliceIn_apply]
    ext i
    cases i using Fin.cases <;> simp [axis]
  have h₁ : ‖sliceIn‖ ≤ 1 :=
    sliceIn.opNorm_le_bound zero_le_one fun v => (norm_slice v).trans_le (one_mul _).symm.le
  have h₂ : ‖sliceIn z‖ ≤ 1 :=
    (norm_slice z).trans_le ((mem_ball_zero_iff.mp hz).le.trans (by norm_num))
  rw [hd]
  exact (Optical.JetProducts.add (T.contDiff.contDiffAt.comp z hc) sliceIn.contDiff.contDiffAt m).trans
    (add_le_add ((SymbolJets.post T hs hc m).trans (height h ht hz hu))
      ((SymbolJets.linear m sliceIn z).trans (max_le h₂ h₁)))

set_option maxHeartbeats 450000 in
theorem composed (m : ℕ) {K L τ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) →
      (∀ i ≤ m+1, C i ≤ L) → jet m (u d Y t) z ≤ K →
      jet m (fun w => (d.G (d.graph Y t w)).val - eta.val) z ≤ B * f.amplitude j ∧
      jet m (Q₁ d Y t) z ≤ B * f.amplitude j := by
  let D := τ + K + 1
  let A := Optical.JetProducts.C m * D^m
  have hd : 1 ≤ D := le_add_of_nonneg_left (add_nonneg hτ.le (zero_le_one.trans hK))
  have hmax : max τ K + 1 ≤ D := add_le_add
    (max_le (le_add_of_nonneg_right (zero_le_one.trans hK)) (le_add_of_nonneg_left hτ.le)) le_rfl
  have ha : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (Optical.JetProducts.one_le m) (one_le_pow₀ hd)
  have hb : 1 ≤ (4:ℝ)^(m+1)*L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL
  refine ⟨A * (4^(m+1)*L),one_le_mul_of_one_le_of_one_le ha hb,?_⟩
  intro p η M H t f j c z C d Y h ht hz hC hu
  have hx := d.graph_target h.inverse ht hz
  have hc := d.opened.mem_nhds (d.contains hx)
  have hs := (d.graph_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hg := (graph h ht hz hu).trans hmax
  have h₁ : ContDiffAt ℝ ∞ (fun w => (d.G w).val - eta.val) (d.graph Y t z) :=
    ((Einstein.raw_smooth d.smooth).contDiffAt hc).sub contDiffAt_const
  have h₂ := ((Einstein.metric_smooth d.smooth).contDiffAt hc).fderiv_right (m := ∞) (by simp)
  have ham := d.input.amplitude_nonneg j
  have bm : 4^m * C m ≤ (4:ℝ)^(m+1) * L :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) (hC m (Nat.le_succ m))
      (d.costs _).le (by positivity)
  have bn : 4^(m+1) * C (m+1) ≤ (4:ℝ)^(m+1) * L :=
    mul_le_mul_of_nonneg_left (hC _ le_rfl) (by positivity)
  rw [mul_assoc A]
  have e₁ := composition (u := d.graph Y t) (f := fun w => (d.G w).val - eta.val)
    h₁ hs hd hg ((matrix d hx m).trans (mul_le_mul_of_nonneg_right bm ham))
  have e₂ := composition (u := d.graph Y t) (f := fderiv ℝ (Einstein.metric d.G))
    h₂ hs hd hg ((derivative d hx m).trans (mul_le_mul_of_nonneg_right bn ham))
  exact ⟨e₁,e₂⟩

end Curvature.Exterior.GraphJets.Model
