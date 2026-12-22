import Curvature.Optical.PositiveMaps

/-!
# Jet estimates with square-sum products

The joint jets in `st:fd094-2:symbol-jets` have independent position
and momentum slots. The coordinate projections have norm at most one
for the Euclidean product on both the source and the target.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.SymbolJets

open Graph.JetBound (finite)
open Optical.JetProducts (jet jet_le nonneg term value)

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {u : E → F} {v : E → G} {x : E}

theorem constant (m : ℕ) (c : F) (x : E) : jet m (fun _ => c) x = ‖c‖ := by
  refine le_antisymm (jet_le fun k _ => ?_) (value (u := fun _ => c) (x := x))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
    exact norm_nonneg _

theorem linear (m : ℕ) (A : E →L[ℝ] F) (x : E) :
    jet m A x ≤ max ‖A x‖ ‖A‖ := by
  refine jet_le fun k _ => ?_
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact le_max_left _ _
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ A = fun _ => A by
      funext y; exact A.hasFDerivAt.fderiv]
    exact ((term (le_refl k)).trans_eq (constant k A x)).trans (le_max_right _ _)

theorem pre {f : F → G} (A : E →L[ℝ] F) (hA : ∀ z, ‖A z‖ ≤ ‖z‖)
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : E) :
    jet m (f ∘ A) x ≤ jet m f (A x) := by
  have hn := A.opNorm_le_bound zero_le_one (fun z => by simpa using hA z)
  refine jet_le fun k hk => ?_
  rw [A.iteratedFDeriv_comp_right hf x (finite k)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
      (fun _ _ => norm_nonneg _) fun _ _ => hn)).trans (term hk))

theorem post (A : F →L[ℝ] G) (hA : ∀ z, ‖A z‖ ≤ ‖z‖)
    (hu : ContDiffAt ℝ ∞ u x) (m : ℕ) :
    jet m (A ∘ u) x ≤ jet m u x := by
  have hn := A.opNorm_le_bound zero_le_one (fun z => by simpa using hA z)
  refine jet_le fun k hk => ?_
  exact (A.norm_iteratedFDeriv_comp_left hu (finite k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (term hk))

theorem pair_smooth (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => WithLp.toLp 2 (u z, v z)) x :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.contDiff.contDiffAt.comp x (hu.prodMk hv)

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem norm_pair (w : WithLp 2 (F × G)) :
    ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith only [mul_nonneg (norm_nonneg w.fst) (norm_nonneg w.snd)]

theorem pair (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (m : ℕ) :
    jet m (fun z => WithLp.toLp 2 (u z, v z)) x ≤ jet m u x + jet m v x := by
  let w := fun z => WithLp.toLp 2 (u z, v z)
  have hw : ContDiffAt ℝ ∞ w x := pair_smooth hu hv
  refine jet_le fun k hk => ContinuousMultilinearMap.opNorm_le_bound
    (add_nonneg nonneg nonneg) fun a => ?_
  have h₁ : iteratedFDeriv ℝ k u x a = (iteratedFDeriv ℝ k w x a).fst :=
    DFunLike.congr_fun ((WithLp.fstL 2 ℝ F G).iteratedFDeriv_comp_left hw (finite k)) a
  have h₂ : iteratedFDeriv ℝ k v x a = (iteratedFDeriv ℝ k w x a).snd :=
    DFunLike.congr_fun ((WithLp.sndL 2 ℝ F G).iteratedFDeriv_comp_left hw (finite k)) a
  refine (norm_pair (iteratedFDeriv ℝ k w x a)).trans ?_
  rw [← h₁, ← h₂, add_mul]
  exact add_le_add (ContinuousMultilinearMap.le_of_opNorm_le (term hk) a)
    (ContinuousMultilinearMap.le_of_opNorm_le (term hk) a)

theorem fst {w : E → WithLp 2 (F × G)} (hw : ContDiffAt ℝ ∞ w x) (m : ℕ) :
    jet m (fun y => (w y).fst) x ≤ jet m w x :=
  post (WithLp.fstL 2 ℝ F G) (WithLp.norm_fst_le F) hw m

theorem snd {w : E → WithLp 2 (F × G)} (hw : ContDiffAt ℝ ∞ w x) (m : ℕ) :
    jet m (fun y => (w y).snd) x ≤ jet m w x :=
  post (WithLp.sndL 2 ℝ F G) (WithLp.norm_snd_le F) hw m

end Curvature.Exterior.SymbolJets
