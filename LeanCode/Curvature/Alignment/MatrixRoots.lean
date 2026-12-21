import Curvature.Alignment.Background
import Curvature.Alignment.MatrixRoots.Comparison
import Curvature.Alignment.MatrixRoots.Smooth

/-!
# Derivatives on the positive matrix cone

Lemma 72.6 (`st:fm096-1:matrix-roots`). The matrix norms in the
derivative estimates are Frobenius norms. The final comparison
`inverse_root_estimate` uses the Euclidean operator norm instead.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm)
open Parabolic.Graph.Coefficient (project project_eq)
variable {n : ℕ} [NeZero n] {G : Sym n} {m M : ℝ}
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024

theorem root_derivative (hG : G ∈ cone n) (H : Sym n) :
    fderiv ℝ root G H = (sylvester (root_pos hG)).symm H := by
  have hd := ((root_smooth n).contDiffAt ((isOpen_cone n).mem_nhds hG)).differentiableAt
    (by simp)
  have he : id =ᶠ[𝓝 G] square ∘ root :=
    ((isOpen_cone n).eventually_mem hG).mono fun _ h => (square_root h).symm
  have hc := (((square_smooth n).differentiable (by simp) _).hasFDerivAt.comp G
    hd.hasFDerivAt).congr_of_eventuallyEq he
  exact (sylvester (root_pos hG)).eq_symm_apply.mpr
    (DFunLike.congr_fun (hc.unique (hasFDerivAt_id _)) H)

theorem compact_bounds {K : Set (Sym n)} (hK : IsCompact K) (hs : K ⊆ cone n) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (K = ∅ → B = 0) ∧ ∀ G ∈ K,
      ‖iteratedFDerivWithin ℝ j root (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j invRoot (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j inverse (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j density (cone n) G‖ ≤ B := by
  have ho := isOpen_cone n
  obtain ⟨A,hA,hA',ha⟩ := derivative_bound ho (root_smooth n) hK hs j
  obtain ⟨B,hB,hB',hb⟩ := derivative_bound ho (invRoot_smooth n) hK hs j
  obtain ⟨C,hC,hC',hc⟩ := derivative_bound ho (inverse_smooth n) hK hs j
  obtain ⟨D,hD,hD',hd⟩ := derivative_bound ho (density_smooth n) hK hs j
  refine ⟨A+B+C+D,by positivity,fun he => by rw [hA' he,hB' he,hC' he,hD' he]; norm_num,?_⟩
  intro S h
  exact ⟨(ha S h).trans (by linarith),(hb S h).trans (by linarith),
    (hc S h).trans (by linarith),(hd S h).trans (by linarith)⟩

theorem interval_bounds (n : ℕ) [NeZero n] (hm : 0 < m) (hM : m ≤ M) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ G ∈ interval n m M,
      ‖iteratedFDerivWithin ℝ j root (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j invRoot (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j inverse (cone n) G‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ j density (cone n) G‖ ≤ B := by
  obtain ⟨B,hB,_,hb⟩ := compact_bounds (compact n hm hM) (subset_cone n hm) j
  exact ⟨B,hB,hb⟩

open scoped MatrixOrder in
theorem field_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → Mat n} (hg : ContDiffOn ℝ ∞ g U)
    (hp : ∀ x ∈ U, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => CFC.sqrt (g x)) U ∧
      ContDiffOn ℝ ∞ (fun x => CFC.sqrt ((g x)⁻¹)) U := by
  have he (x) (hx : x ∈ U) : (project n (g x)).val = g x :=
    project_eq (isHermitian_iff_isSymm.mp (hp x hx).isHermitian)
  have hm : MapsTo (fun x => project n (g x)) U (cone n) := by
    intro x hx
    change (project n (g x)).val.PosDef
    rw [he x hx]
    exact hp x hx
  have hh := (project n).contDiff.comp_contDiffOn hg
  refine ⟨((includeL n).contDiff.comp_contDiffOn ((root_smooth n).comp hh hm)).congr ?_,
    ((invRoot_smooth n).comp hh hm).congr ?_⟩
  · intro x hx
    change CFC.sqrt (g x) = (root (project n (g x))).val
    rw [root_val,he x hx]
  · intro x hx
    change CFC.sqrt ((g x)⁻¹) = invRoot (project n (g x))
    rw [invRoot_eq (hm hx),he x hx]

end Curvature.Alignment.MatrixRoots
