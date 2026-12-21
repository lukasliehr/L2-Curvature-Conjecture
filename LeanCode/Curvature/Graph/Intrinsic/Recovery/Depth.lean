import Curvature.Graph.Intrinsic.Bounds.Ambient

/-!
# Number of initial caps needed for each curvature order

For `st:a15-induced:persistence`, the unweighted ambient
estimates already suffice once the common integer exceeds
`(max 1 q + 3) / ε`.
-/

open Set

namespace Curvature.Graph.Intrinsic

theorem depth_le {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/4)) {m n j : ℕ}
    (hn : ((m:ℝ)+3)/ε < (n:ℝ)) (hj : j ≤ m) : ambientDepth j ≤ n+3 := by
  have h₀ : m+3 < n := by
    have h : (m:ℝ)+3 ≤ ((m:ℝ)+3)/ε :=
      le_div_self (by positivity) he.1 (by linarith [he.2])
    exact_mod_cast h.trans_lt hn
  have hd (k : ℕ) (hk : k ≤ j+2) : Envelopes.depth 0 k ≤ n+3 := by
    simp only [Envelopes.depth,Envelopes.n,sub_zero,div_one,Nat.floor_natCast]
    omega
  rw [ambientDepth,envelopeDepth,Envelopes.Hdepth,Envelopes.Ldepth,if_pos rfl]
  refine max_le (by omega) (max_le (Finset.sup_le ?_) (hd 2 (by omega)))
  intro k hk
  exact hd k (by have := (Finset.mem_Icc.mp hk).2; omega)

end Curvature.Graph.Intrinsic
