import Curvature.Registration.EndModel
import Curvature.Registration.ReversedPrefix.Graphs

/-!
# Canonical wave models at the exterior centres

For `st:fe001-1:local` use the given wave on the common annulus.
Every permitted centre has a translated vacuum cylinder and a
five-ball chart with exactly the two reversed initial forms.
`Registration.Physical.small_graphs_of_match` uses that chart at the
chosen height and slope tolerance.
-/

open Filter Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Propagation

open Registration.EndModel
open Harmonic (X)
open Einstein.EndWaves (Wave)
open Weighted.TensorChange (Comparable)

theorem translated_match (D : MaximalData) {m : ℕ} {a B r R d s : ℝ}
    (c : Harmonic.ExteriorChart D.metric s (25/8)) {g : Einstein.X → Einstein.Sym 4}
    (ha : 0 < a) (hr : s+2 < r)
    (hc : ∀ y ∈ Weighted.exterior s, Comparable (c.G y) 4⁻¹ 4)
    (hg : Wave m r R a d B c.G (c.J D.k) g) (q : X) (hq : r+8 < ‖q‖) (hR : ‖q‖+8 < R) :
    ∃ x : D.M, Match D x a B (translate q g) (label c.y q) := by
  have ht : q ∈ c.y.target := c.mem_target.mpr (by linarith)
  let x := c.y.symm q
  have hx : x ∈ c.y.source := c.y.map_target ht
  have he : c.y x = q := c.y.right_inv ht
  have htarget : ∀ z ∈ ball (0:X) 5, z+q ∈ c.y.target := by
    intro z hz
    have hh := shifted_annulus hq hR ((mem_ball_zero_iff.mp hz).trans (by norm_num : (5:ℝ) < 6))
    exact c.mem_target.mpr (by linarith [hh.1])
  have hb := base ha hr hq hR hg
  rw [← he] at htarget hb
  refine ⟨x,?_⟩
  rw [← he]
  exact match_of_base (translated_model ha hr (by rwa [he]) (by rwa [he]) hg hc)
    c.chart hx htarget hb

end Curvature.Propagation
