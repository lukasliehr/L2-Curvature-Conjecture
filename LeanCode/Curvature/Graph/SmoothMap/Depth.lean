import Curvature.Graph.SmoothMap.Constants

/-!
# Number of input caps for the shifted rectangle

The leading two derivatives of the graph map use the envelopes
only through order three. The strict lower bound on n controls
the floor-plus-one choice even at integral quotients.
-/

open Set
noncomputable section

namespace Curvature.Graph.SmoothMap

theorem depth_bound {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/4)) {n : ℕ}
    (hn : 4/ε < (n:ℝ)) : depth (-1/2+ε) ≤ n+3 := by
  let β := 1/2-(-1/2+ε)
  have he' : 1-β = ε := by dsimp [β]; ring
  have hp : 0 < (n:ℝ) := (div_pos (by norm_num : (0:ℝ) < 4) he.1).trans hn
  have hn' : 0 < n := by exact_mod_cast hp
  have hd (j : ℕ) (hj : j ≤ 3) : Envelopes.depth β j ≤ n+3 := by
    have hc : ((j-2+3:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show j-2+3 ≤ 4 by omega)
    have hε := he.1
    have hq : ((j-2+3:ℕ):ℝ) / ε < n :=
      (div_le_div_of_nonneg_right hc he.1.le).trans_lt hn
    have hf := (Nat.floor_le (by positivity : 0 ≤ ((j-2+3:ℕ):ℝ) / ε)).trans_lt hq
    have ht : ⌊((j-2+3:ℕ):ℝ) / ε⌋₊ < n := by exact_mod_cast hf
    rw [Envelopes.depth,Envelopes.n,he']
    omega
  have hr (m : ℕ) (hm : m ≤ 2) : Graph.Coefficients.rowDepth β m ≤ n+3 := by
    rw [Graph.Coefficients.rowDepth,Envelopes.Hdepth,Envelopes.Ldepth,if_pos rfl]
    refine max_le (by omega) (max_le (Finset.sup_le ?_) (hd 2 (by decide)))
    intro j hj
    have h := (Finset.mem_Icc.mp hj).2
    exact hd j (by omega)
  exact max_le (hr 0 (by decide)) (max_le (hr 1 (by decide)) (hr 2 le_rfl))

end Curvature.Graph.SmoothMap
