import Curvature.Optical.MassiveShear.Coefficients.Gram

/-!
# The trace of the second form and the source

For `st:fd116-1:coefficients`. The vectors `E_a` form an orthonormal frame of the screen, so
`τ = Σ_aχ(E_a,E_a)` has order `3/2`, and the components `2^{-1/2}dτ(E_a)` of the source have order
`5/2`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open PhaseSlab (ScreenFrame tau)
open Sharp (X)
open Sobolev (axis)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The trace `τ` of the second form. -/
def tauA (z : ℝ × Space × X) : ℝ := tau G.phase (z.1,z.2.1) (P.ang z.2.2)

/-- The derivatives `dτ(E_a)`. -/
def dtauA (a : Fin 2) (z : ℝ × Space × X) : ℝ := sx (G.tauA P) z (G.screenA P a z)

variable {G} (h : G.Exterior) (hc : G.Coordinates) {z : ℝ × Space × X}
include h hc

/-- The phase is constant along the columns. -/
theorem Exterior.covA_column (hz : z ∈ (G.box P.toWindow).dom) (v : X) :
    G.covA P z (G.columnA P z v) = 0 := by
  rw [h.covA_eq P hz]
  exact congrArg Prod.fst (h.map_column P hc hz v)

/-- The columns are orthogonal to the normal. -/
theorem Exterior.normal_column (hz : z ∈ (G.box P.toWindow).dom) (v : X) :
    G.metricA z (G.columnA P z v) (G.normalA P z) = 0 := by
  rw [metricA_symm P hz,h.normalA_eq P hz,map_neg,_root_.map_smul,neg_apply,smul_apply,
    h.metric_grad P hz,h.covA_column P hc hz,smul_zero,neg_zero]

/-- The vectors `E_a` form an orthonormal frame of the screen. -/
theorem Exterior.screen_frame (hz : z ∈ (G.box P.toWindow).dom) :
    ScreenFrame G.phase (z.1,z.2.1) (P.ang z.2.2) fun a => ((0:ℝ),G.screenA P a z) := by
  refine ⟨fun a => ⟨?_,?_⟩,fun a b => ?_⟩
  · exact G.slab.space_time (z.1,z.2.1) _ _
  · exact (G.slab.space_space (z.1,z.2.1) _ _).trans (h.normal_column P hc hz _)
  · exact (G.slab.space_space (z.1,z.2.1) _ _).trans (h.frame_ortho P hc hz a b)

theorem Exterior.tauA_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.tauA P z = ∑ a, G.chiA P z (G.screenA P a z) (G.screenA P a z) :=
  (h.screen_frame P hc hz).tau hz.1 (mem_univ _)

/-- `τ` has order `3/2`. -/
theorem Exterior.tauA : Symbol (G.box P.toWindow) (3/2) (G.tauA P) :=
  (Symbol.sum _ fun a _ => (((h.chiA P hc).clm_apply (h.screenA_zero P hc a)).clm_apply
    (h.screenA_zero P hc a)).cast (s' := 3/2) (by norm_num)).congr
      fun z hz => h.tauA_eq P hc hz

/-- The components of the source have order `5/2`. -/
theorem Exterior.dtauA (a : Fin 2) : Symbol (G.box P.toWindow) (5/2) (G.dtauA P a) :=
  ((h.tauA P hc).dx.clm_apply (h.screenA_zero P hc a)).cast (by norm_num)

end Geometry
end Curvature.Optical.MassiveShear
