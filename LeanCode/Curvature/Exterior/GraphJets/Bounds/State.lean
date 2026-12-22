import Curvature.Exterior.GraphJets.Bounds.Composition
import Curvature.Exterior.GraphJets.Coefficients
import Curvature.Exterior.GraphJets.Slope
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Lower and highest derivatives of the graph coefficient input

For `st:fd094-1:graph-jets`, the slope uses one more derivative than
the graph height. On the first differentiation the flat part of the
metric drops out and the remaining metric derivative retains its
small amplitude.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets.Bounds

open Einstein (Mat SpatialVector eta)
open Optical.JetProducts (jet jet_le term mono)
open Extension.Ball.Density (D₂)
open Interior (O)

def stateCost (K B : ℝ) := max (B + ‖eta.val‖) K

variable {m : ℕ} {K B : ℝ}
    {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

theorem stateCost_ge (K B : ℝ) : B ≤ stateCost K B :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)

include h ht hz

theorem u_first : jet 1 (u d Y t) z ≤ τ + 2 := by
  have hv : d.height Y t z ∈ Icc 0 τ := (d.graph_target h.inverse ht hz).1
  refine jet_le fun k hk => ?_
  interval_cases k
  · rw [norm_iteratedFDeriv_zero,u,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hv.1,abs_of_nonneg ht.1]
                                  exact add_le_add hv.2 (ht.2.trans d.short))
  · have he : fderiv ℝ (u d Y t) z = innerSL ℝ (slope d Y t z) :=
      Weighted.Elliptic.dual_eq fun _ => rfl
    rw [norm_iteratedFDeriv_one,he,innerSL_apply_norm,slope_eq]
    exact (h.slope t ht z hz).trans ((min_le_left _ _).trans (by linarith [d.time]))

private theorem matrix_smooth :
    ContDiffAt ℝ ∞ (fun w => (d.G (d.graph Y t w)).val) z :=
  ((Einstein.raw_smooth d.smooth).contDiffAt
    (d.opened.mem_nhds (d.contains (d.graph_target h.inverse ht hz)))).comp z
      ((d.graph_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz))

theorem state_jets (hm : 1 ≤ m) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hG : jet m (fun w => (d.G (d.graph Y t w)).val - eta.val) z ≤ B * f.amplitude j)
    (hu : jet m (u d Y t) z ≤ K) :
    jet (m-1) (state d Y t) z ≤ stateCost K B ∧
      jet m (state d Y t) z ≤ stateCost K B * (1 + ‖iteratedFDeriv ℝ (m+1) (u d Y t) z‖) := by
  let G := fun w => (d.G (d.graph Y t w)).val
  let T := ‖iteratedFDeriv ℝ (m+1) (u d Y t) z‖
  have hg := matrix_smooth h ht hz
  have hs := (slope_smooth h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have ht' : 0 ≤ T := norm_nonneg _
  have hK' : K ≤ stateCost K B := le_max_right _ _
  have hR : 1 ≤ stateCost K B := hK.trans hK'
  have hmatrix : jet m G z ≤ stateCost K B := by
    have hsum := Optical.JetProducts.add (hg.sub (contDiffAt_const (c := eta.val)))
      (contDiffAt_const (c := eta.val)) m
    have he : (fun x => G x - eta.val) + (fun _ => eta.val) = G :=
      funext fun _ => sub_add_cancel _ _
    rw [he,SymbolJets.constant] at hsum
    exact hsum.trans ((add_le_add (hG.trans (mul_le_of_le_one_right
      (zero_le_one.trans hB) h.amplitude)) le_rfl).trans (le_max_left _ _))
  have hl := slope_jet h ht hz (m-1)
  rw [Nat.sub_add_cancel hm,slopeFactor,one_mul] at hl
  have hu' : jet (m+1) (u d Y t) z ≤ K + T := by
    refine jet_le fun k hk => ?_
    rcases Nat.eq_or_lt_of_le hk with rfl | hk'
    · exact le_add_of_nonneg_left (zero_le_one.trans hK)
    exact ((term (Nat.le_of_lt_succ hk')).trans hu).trans (le_add_of_nonneg_right ht')
  have hh := slope_jet h ht hz m
  rw [slopeFactor,one_mul] at hh
  refine ⟨(jet_pair hg hs (m-1)).trans (max_le
    ((mono (Nat.sub_le ..)).trans hmatrix) (hl.trans (hu.trans hK'))),
    (jet_pair hg hs m).trans (max_le ?_ ((hh.trans hu').trans ?_))⟩
  · exact hmatrix.trans (le_mul_of_one_le_right (zero_le_one.trans hR)
      (le_add_of_nonneg_right ht'))
  · rw [mul_add,mul_one]
    exact add_le_add hK' (le_mul_of_one_le_left ht' hR)

theorem state_deriv (hB : 1 ≤ B)
    (hG : jet 1 (fun w => (d.G (d.graph Y t w)).val - eta.val) z ≤ B * f.amplitude j) :
    ‖iteratedFDeriv ℝ 1 (state d Y t) z‖ ≤ B * (f.amplitude j + ‖D₂ (u d Y t) z‖) := by
  have hg := matrix_smooth h ht hz
  have hs := (slope_smooth h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hm := (term (le_refl 1)).trans hG
  rw [norm_iteratedFDeriv_one,fderiv_sub_const] at hm
  have hp := slope_deriv h ht hz
  rw [slopeFactor,one_mul] at hp
  unfold state
  rw [iteratedFDeriv_prodMk hg hs (Graph.JetBound.finite 1),ContinuousMultilinearMap.opNorm_prod,
    norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,mul_add]
  have hb := zero_le_one.trans hB
  exact max_le (hm.trans (le_add_of_nonneg_right (by positivity)))
    ((hp.trans (le_mul_of_one_le_left (norm_nonneg _) hB)).trans
      (le_add_of_nonneg_left (mul_nonneg hb (d.input.amplitude_nonneg j))))

end Curvature.Exterior.GraphJets.Bounds
