import Curvature.Sequence.InitialHierarchy.Pairing

/-!
# Divergence of the pairing current

For `st:remainder-flux:initial-hierarchy` the metric is parallel, so
differentiation passes through each permutation, paired trace, and
the final raising. The second derivative acts also on the previous
derivative slot before the trace is taken.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Current (traces_add traces_ortho regular_traces covAlong_traces)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {p : M} {d : ℕ}
    {F : Field X M 0 d}

local instance tangent (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  tangent_finite S p

theorem regular_permute {r : ℕ} (e : Fin r ≃ Fin d) (hF : RegularOn b₀ ∞ F univ) :
    RegularOn b₀ ∞ (fun q => permute e (F q)) univ := by
  intro χ hχ i j
  rw [Subsingleton.elim i Fin.elim0]
  refine (hF χ hχ Fin.elim0 (j ∘ e.symm)).congr ?_
  intro x hx
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hx.1
  rw [inChart_apply b₀ hχ hq,inChart_apply b₀ hχ hq,permute_components]

theorem covAlong_permute (Y : TangentField X M)
    {r : ℕ} (e : Fin r ≃ Fin d) (hF : RegularOn b₀ ∞ F univ) :
    covAlong b₀ hg.toSmoothMetric Y (fun q => permute e (F q)) p =
      permute e (covAlong b₀ hg.toSmoothMetric Y F p) := by
  apply (components (preferred b₀ p) _ _).injective
  funext ⟨i,j⟩
  rw [Subsingleton.elim i Fin.elim0,permute_components]
  have h := moving_derivative hg.toSmoothMetric Y isOpen_univ (mem_univ p) hF
    Fin.elim0 (j ∘ e.symm)
  refine (moving_derivative hg.toSmoothMetric Y isOpen_univ (mem_univ p)
    (regular_permute e hF) Fin.elim0 j).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b₀ g Y isOpen_univ (mem_univ p)] with t ht
  obtain ⟨q,_,B,_,he⟩ := ht
  simp only [he,permute_components]

theorem regular_combine {T : Field X M 0 (d+(d+1))} (hT : RegularOn b₀ ∞ T univ) :
    RegularOn b₀ ∞ (fun q => combine (hg.flat q) (T q)) univ :=
  hg.smooth_raiseSlot b₀ 0 0
    (regular_traces hg.toSmoothMetric (regular_permute (reorder d) hT))

theorem covAlong_combine (Y : TangentField X M)
    {T : Field X M 0 (d+(d+1))} (hT : RegularOn b₀ ∞ T univ) :
    covAlong b₀ hg.toSmoothMetric Y (fun q => combine (hg.flat q) (T q)) p =
      combine (hg.flat p) (covAlong b₀ hg.toSmoothMetric Y T p) := by
  have hp := regular_permute (reorder d) hT
  have h := covAlong_raiseSlot hg.toSmoothMetric Y isOpen_univ (mem_univ p)
    (regular_traces hg.toSmoothMetric hp) 0 0
  rw [covAlong_traces hg.toSmoothMetric Y isOpen_univ (mem_univ p) hp,
    covAlong_permute hg Y _ hT] at h
  exact h

variable (F : Field X M 0 d)
local notation "dF" => covariantDerivative b₀ hg.toSmoothMetric F
local notation "ddF" => covariantDerivative b₀ hg.toSmoothMetric dF

def currentTensor : Field X M 1 0 :=
  fun p => combine (hg.flat p) (product (F p) (dF p))

def current : TangentField X M := vectorFieldEquiv X M (currentTensor hg F)

theorem current_component (e : Frame hg p) (i : Spatial) :
    e.val.repr (current hg F p) i =
      ∑ J, components e.val 0 d (F p) (Fin.elim0,J) *
        components e.val 0 (d+1) (dF p) (Fin.elim0,Fin.cons i J) :=
  (DivCurl.vector_component e.val (currentTensor hg F p) i).trans
    (combine_components (hg.flat p) (hg.symm p) e.val (fun a l => e.property a l) _ _ i)

variable {F}

theorem current_regular (hF : RegularOn b₀ ∞ F univ) :
    RegularOn b₀ ∞ (currentTensor hg F) univ :=
  regular_combine hg (hF.product (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF))

theorem current_smooth (hF : RegularOn b₀ ∞ F univ) : SmoothOn (current hg F) univ :=
  smooth_vectorFieldEquiv b₀ isOpen_univ (current_regular hg hF)

private theorem current_derivative (hF : RegularOn b₀ ∞ F univ) (v : TangentSpace S p) :
    covAt b₀ hg.toSmoothMetric (currentTensor hg F) p v =
      combine (hg.flat p) (product (Tensor.insert 0 v (dF p)) (dF p)) +
      combine (hg.flat p) (product (F p) (Tensor.insert 0 v (ddF p))) := by
  classical
  let Y : TangentField X M := Function.update (0 : TangentField X M) p v
  have hZ := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  have h := covAlong_combine hg Y (p := p) (hF.product hZ)
  rw [covAlong_product hg.toSmoothMetric Y isOpen_univ (mem_univ p) hF hZ,combine_add] at h
  simp only [covAlong,show Y p = v from Function.update_self ..] at h
  rw [covariantDerivative_insert,covariantDerivative_insert]
  exact h

theorem current_divergence (hF : RegularOn b₀ ∞ F univ) (e : Frame hg p) :
    hg.divergence (current hg F) p = hg.tensorNorm (dF p) ^ 2 +
      ∑ i, ∑ J : Fin d → Spatial, components e.val 0 d (F p) (Fin.elim0,J) *
        components e.val 0 (d+2) (ddF p) (Fin.elim0,Fin.cons i (Fin.cons i J)) := by
  rw [SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e.val,
    hg.covariant_square_ortho e.val e.property,sum_tuples_succ,← Finset.sum_add_distrib]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e.val.repr (hg.vectorDerivative (current hg F) p (e.val i)) i = _
  unfold current
  rw [← vectorFieldEquiv_covAt b₀ hg.toSmoothMetric isOpen_univ (mem_univ p)
    (current_regular hg hF),DivCurl.vector_component,current_derivative hg hF,
    map_add,Pi.add_apply,combine_components _ (hg.symm p) _ (fun a l => e.property a l),
    combine_components _ (hg.symm p) _ (fun a l => e.property a l)]
  simp only [insert_basis,sq]

end Curvature.Sequence.InitialHierarchy
