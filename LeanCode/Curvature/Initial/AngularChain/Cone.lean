import Curvature.Alignment.MatrixRoots.Differential

/-!
# Smooth normalization functions

The matrix and scalar assertions of Lemma 49.4
(`st:fm062-1:angular-chain`). Include the inverse with values in
the symmetric subspace, as well as the full matrix inverse.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.AngularChain

open Einstein (Mat Sym symm)
open Alignment.MatrixRoots (cone inverse)
open Parabolic.Graph.Coefficient (project project_eq)

def symmetricInverse {n : ℕ} (G : Sym n) := project n (inverse G)

theorem symmetricInverse_val {n : ℕ} (G : Sym n) : (symmetricInverse G).val = G.val⁻¹ :=
  project_eq (symm G).inv

theorem matrices (n : ℕ) :
    IsOpen (cone n) ∧ (∀ G ∈ cone n, 0 < G.val.det) ∧
    ContDiffOn ℝ ∞ (fun G : Sym n => G.val.det) (cone n) ∧
    ContDiffOn ℝ ∞ (fun G : Sym n => G.val⁻¹) (cone n) ∧
    ContDiffOn ℝ ∞ symmetricInverse (cone n) ∧ MapsTo symmetricInverse (cone n) (cone n) := by
  have hi := Alignment.MatrixRoots.inverse_smooth n
  refine ⟨Alignment.MatrixRoots.isOpen_cone n,fun G hG => (show G.val.PosDef from hG).det_pos,
    (Alignment.MatrixRoots.det_smooth n).contDiffOn,hi,
    (project n).contDiff.comp_contDiffOn hi,fun G hG => ?_⟩
  change (symmetricInverse G).val.PosDef
  rw [symmetricInverse_val]
  exact (show G.val.PosDef from hG).inv

theorem reciprocal_root : ContDiffOn ℝ ∞ (fun h : ℝ => (√h)⁻¹) (Ioi 0) :=
  (contDiffOn_id.sqrt fun _ hh => (show (0:ℝ) < _ from hh).ne').inv
    fun _ hh => (Real.sqrt_pos.mpr hh).ne'

theorem power : ContDiffOn ℝ ∞ (fun h : ℝ => h^(-(1/2:ℝ))) (Ioi 0) := by
  refine reciprocal_root.congr fun h hh => ?_
  rw [Real.rpow_neg (le_of_lt hh),← Real.sqrt_eq_rpow]

end Curvature.Initial.AngularChain
