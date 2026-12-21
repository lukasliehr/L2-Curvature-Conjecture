import Curvature.Graph.CoefficientFormula.Identity
import Curvature.Graph.FirstJets
import Curvature.Graph.CoefficientFormula.Smooth

/-!
# Euclidean norms in the untraced estimate

For `st:fd030-3:coefficients`, the length of the full Hessian
array bounds its operator norm. A single operator norm controls
all terms in the second form before taking the trace.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512

private theorem uniform_aux {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set D} (hk : IsCompact K) (T : D → E → F)
    (ha : ∀ c v w, T c (v+w) = T c v + T c w)
    (hm : ∀ c r v, T c ((r:ℝ) • v) = r • T c v)
    (ht : ∀ v, ContDiffOn ℝ ∞ (fun c => T c v) K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c ∈ K, ∀ z, ‖T c z‖ ≤ C * ‖z‖ := by
  let L : D → E →L[ℝ] F := fun c => LinearMap.toContinuousLinearMap {
    toFun := T c
    map_add' := ha c
    map_smul' := hm c }
  have hl : ContDiffOn ℝ ∞ L K := contDiffOn_clm_apply.mpr ht
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hl.continuousOn
  exact ⟨max C 1,le_max_right _ _,fun c hc z =>
    (L c).le_of_opNorm_le ((hC c hc).trans (le_max_left C 1)) z⟩

private theorem slot_smooth (z : Raw) :
    ContDiffOn ℝ ∞ (fun c => untraced c z) good :=
  (contDiffOn_piLp 2).mpr fun a => component_smooth a.1 a.2 z

theorem uniform {K : Set Jet} (hk : IsCompact K) (hs : K ⊆ good) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c ∈ K, ∀ z : Raw, ‖untraced c z‖ ≤ C * ‖z‖ :=
  uniform_aux (D := Jet) (E := Raw) (F := FormArray) hk (fun c z => untraced c z)
    (fun c v w => map_add (untraced c) v w) (fun c r v => map_smul (untraced c) r v)
    (fun z => (slot_smooth z).mono hs)

private theorem triple_le {D E F : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (x : D) (y : E) (z : F) :
    ‖(x,y,z)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))) (max_le
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (by positivity)))

theorem raw_le (x : Hess) (y : RSpace) (z : MSpace) :
    ‖((x,y,z) : Raw)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := triple_le x y z

def hessianArray (H : Hess) : FormArray :=
  WithLp.toLp 2 fun a => H (axis a.1) (axis a.2)

private theorem operator_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) :
    ‖T‖ ^ 2 ≤ ∑ j : Fin 3, ‖T (axis j)‖ ^ 2 := by
  refine Real.le_sqrt (norm_nonneg _) (by positivity) |>.mp ?_
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  rw [applied_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm _ (‖x‖^2),EuclideanSpace.real_norm_sq_eq]
  simpa only [Real.norm_eq_abs,sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun j => ‖x j‖) (fun j => ‖T (axis j)‖)

theorem hessian_le (H : Hess) : ‖H‖ ≤ ‖hessianArray H‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  exact (operator_le H).trans (Finset.sum_le_sum fun i _ => operator_le (H (axis i)))

def boundFactor (Z : Plan L Λ M) :=
  (uniform (FirstJets.isCompact_compactSet Z.c.C_ge Z.c.a)
    (FirstJets.compactSet_good Z.c.C_ge Z.c.a)).choose

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem factor_one (Z : Plan L Λ M) : 1 ≤ boundFactor Z :=
  (uniform (FirstJets.isCompact_compactSet Z.c.C_ge Z.c.a)
    (FirstJets.compactSet_good Z.c.C_ge Z.c.a)).choose_spec.1

end Curvature.Graph.CoefficientFormula
