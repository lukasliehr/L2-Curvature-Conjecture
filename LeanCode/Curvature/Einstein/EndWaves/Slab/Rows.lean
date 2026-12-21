import Curvature.Einstein.EndWaves.Truncation
import Curvature.Einstein.CanonicalSlab

/-!
# State rows before imposing the canonical gauge

For step 3 of `st:fe001-1:waves`, store the second form in the spatial
block of the time row. The three other rows are the exact derivatives
of the canonical metric. This lets the spatial coefficient calculus
act before the initial velocity is assembled.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Slab

open CanonicalData (symmetrize)
open CanonicalSlab (initialMetric initialVelocity canonicalPatch)
open ConstraintFields (Field Patch)
open Reduction (E State decode)
open Iteration (initialState initialState_space initialState_time)
open Extension.Ball.Density (D₁)
open Sobolev (axis)

variable {s : ℝ} {p : ℕ} {h k : Field}

open scoped Matrix.Norms.L2Operator in
theorem initial_smooth (hp : Patch univ h k) : ContDiff ℝ ∞ (initialMetric h) :=
  (entryEquiv 4).contDiff.comp (CanonicalSlab.data_smooth hp).1

open scoped Matrix.Norms.Frobenius

def pad : Mat 3 →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun A := entryEquiv 4 (symmetrize (block 0 0 0 A))
    map_add' := by
      intro A B
      rw [← map_add]
      apply congrArg (entryEquiv 4)
      apply Subtype.ext
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [symmetrize,symmetric]
      ring
    map_smul' := by
      intro r A
      rw [RingHom.id_apply,← map_smul]
      apply congrArg (entryEquiv 4)
      apply Subtype.ext
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [symmetrize,symmetric]
      ring }

theorem pad_val {A : Mat 3} (ha : A.IsSymm) :
    (decode (pad A)).val = block 0 0 0 A := by
  change ((entryEquiv 4).symm (entryEquiv 4 _)).val = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply CanonicalData.symmetrize_eq
  rw [Matrix.IsSymm,block_transpose,ha.eq]

def raw (h k : Field) : SpatialVector → State := initialState (initialMetric h) (pad ∘ k)

theorem raw_smooth (hp : Patch univ h k) : ContDiff ℝ ∞ (raw h k) :=
  Iteration.initialState_smooth (initial_smooth hp)
    (pad.contDiff.comp (contDiffOn_univ.mp hp.smooth_second))

theorem initial_affine (hp : Patch univ h k) :
    initialMetric h = fun x => pad (h x) + initialMetric 0 x := by
  funext x
  apply decode.injective
  rw [map_add]
  apply Subtype.ext
  have he (f : Field) : decode (initialMetric f x) = CanonicalData.g₀ f x :=
    congrFun (CanonicalSlab.pull_initial f k).1 x
  rw [he,Submodule.coe_add,pad_val ((canonicalPatch hp).metric_symm trivial),he,
    (canonicalPatch hp).g₀_val (mem_univ x),CanonicalData.g₀,CanonicalData.diag_val,
    Pi.zero_apply,CanonicalData.symmetrize_eq Matrix.isSymm_zero]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem raw_space (hp : Patch univ h k) (i : Fin 3) :
    Reduction.row i.succ ∘ raw h k = fun x => pad (D₁ h x i) := by
  funext x
  rw [Function.comp_apply,raw,initialState_space,initial_affine hp]
  change fderiv ℝ (fun y => (pad ∘ h) y + initialMetric 0 0) x _ = _
  have hh := ((contDiffOn_univ.mp hp.smooth_metric).differentiable (by simp) x).hasFDerivAt
  rw [fderiv_add_const]
  exact DFunLike.congr_fun (pad.hasFDerivAt.comp x hh).fderiv (axis i)

theorem controlled_rows {u : ℝ → SpatialVector → State}
    (hu : ∀ R, s+3+20 < R → ContDiff ℝ ∞ (u R))
    (hr : ∀ i, Controlled s p (fun R => Reduction.row i ∘ u R)) : Controlled s p u := by
  refine ⟨hu,fun α hα => ?_⟩
  choose B hB hb using fun i => (hr i).2 α hα
  refine ⟨∑ i, B i,ENNReal.sum_lt_top.mpr fun i _ => hB i,fun R hR => ?_⟩
  let v := Mixed.derivs axis α (u R)
  have hc : Continuous v := (Iteration.Commutator.smooth_jet (hu R hR) α).continuous
  let w (i) (x) := ‖Reduction.row i (v x)‖
  have hw (i) : Continuous (w i) := ((Reduction.row i).continuous.comp hc).norm
  refine le_trans (b := eLpNorm (∑ i, w i) 2 volume) (eLpNorm_mono fun x => ?_)
    ((eLpNorm_sum_le (fun i _ => (hw i).aestronglyMeasurable) (by norm_num)).trans ?_)
  · change ‖v x‖ ≤ _
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [Reduction.norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · refine Finset.sum_le_sum fun i _ => ?_
    have hi := hb i R hR
    dsimp only at hi
    rw [Iteration.Commutator.jet_linear (hu R hR)] at hi
    exact (eLpNorm_norm (Reduction.row i ∘ v)).trans_le hi

variable {g l : Field} {a b : ℝ → Field}

theorem raw_controlled (h : Truncated s p g l a b) :
    Controlled s p (fun R => raw (a R) (b R)) := by
  apply controlled_rows (fun R hR => raw_smooth (h.patch R hR))
  intro i
  cases i using Fin.cases with
  | zero =>
    have he (R) : Reduction.row 0 ∘ raw (a R) (b R) = pad ∘ b R :=
      funext fun _ => initialState_time _ _ _
    simp_rw [he]
    exact h.second.linear pad
  | succ i =>
    have hc := (h.gradient.linear
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Mat 3) i)).linear pad
    refine ⟨fun R hr => ?_,fun α hα => (hc.2 α hα).congr (fun R hr x => ?_)⟩
    · dsimp only
      rw [raw_space (h.patch R hr) i]
      exact hc.1 R hr
    · exact congrArg (fun f => ‖Mixed.derivs axis α f x‖) (raw_space (h.patch R hr) i)

end Curvature.Einstein.EndWaves.Slab
