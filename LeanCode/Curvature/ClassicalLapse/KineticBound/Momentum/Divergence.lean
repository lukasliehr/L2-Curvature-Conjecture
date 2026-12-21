import Curvature.ClassicalLapse.KineticBound.Momentum.Basic

/-!
# The momentum identity in an orthonormal frame

For `st:fd207-2:kinetic-bound`, symmetry of the two lower
indices is differentiated before using the momentum constraint.
The remaining term is precisely the metric pairing with the
Hessian of the lapse.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open Sequence.InitialHierarchy (combine combine_components combine_add regular_combine
  covAlong_combine covAlong_permute)
open Bochner (dfTensor)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g) {n η : M → ℝ} {p : M}

attribute [local instance] tangent

local notation "dn" => dfTensor b₀ hg.toSmoothMetric n
local notation "dK" => covariantDerivative b₀ hg.toSmoothMetric (ofFormField k)
local notation "Hₙ" => hessian b₀ hg.toSmoothMetric n

namespace Momentum

private def flipSlots := Equiv.swap (0 : Fin 2) 1

private theorem flip_field (hs : ∀ q v w, k q v w = k q w v) :
    (fun q => permute flipSlots (ofFormField k q)) = ofFormField k := by
  funext q
  apply (components (preferred b₀ q) _ _).injective
  funext ⟨i,J⟩
  rw [Subsingleton.elim i Fin.elim0,permute_components]
  simp only [components_eq_evaluate,ofFormField,ofBilinear_apply,Function.comp_apply,
    flipSlots,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact hs q _ _

private theorem flip_cons (i j : Spatial) :
    ![i,j] ∘ flipSlots.symm = ![j,i] := by
  funext l
  fin_cases l <;> simp [flipSlots]

theorem derivative_symm (hk : RegularOn b₀ ∞ (ofFormField k) univ)
    (hs : ∀ q v w, k q v w = k q w v) (e : Frame hg p) (a i j : Spatial) :
    components e.val 0 3 (dK p) (Fin.elim0,![a,i,j]) =
      components e.val 0 3 (dK p) (Fin.elim0,![a,j,i]) := by
  classical
  let Y : TangentField X M := Function.update (0 : TangentField X M) p (e.val a)
  have he := covAlong_permute hg Y (p := p) flipSlots hk
  rw [flip_field hs] at he
  have hh := congrArg (fun T => components e.val 0 2 T (Fin.elim0,![i,j])) he
  simp only [covAlong,show Y p = e.val a from Function.update_self ..] at hh
  rw [permute_components,flip_cons,← covariantDerivative_insert,insert_basis,insert_basis] at hh
  exact hh

theorem momentum (hk : RegularOn b₀ ∞ (ofFormField k) univ)
    (hs : ∀ q v w, k q v w = k q w v) (hd : ∀ q, Initial.divergence hg k q = 0)
    (e : Frame hg p) (i : Spatial) :
    ∑ a, components e.val 0 3 (dK p) (Fin.elim0,![a,a,i]) = 0 := by
  have he : Matrix.of (fun a l => hg.flat p (e.val a) (e.val l)) = 1 := by
    ext a l
    rw [Matrix.one_apply]
    exact e.property a l
  have hh := Initial.divergence_components hg k e.val i
  rw [hd,LinearMap.zero_apply] at hh
  simp only [Initial.inverseGram,he,inv_one,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq] at hh
  exact (Finset.sum_congr rfl fun a _ => derivative_symm hg hk hs e a a i).trans hh.symm

private theorem two (a i : Spatial) :
    Fin.cons a (Fin.cons i (Fin.elim0 : Fin 0 → Spatial)) = ![a,i] := by
  funext j
  fin_cases j <;> rfl

private theorem three (a i : Spatial) :
    Fin.cons a (![a,i] : Fin 2 → Spatial) = ![a,a,i] := by
  funext j
  fin_cases j <;> rfl

theorem divergence (hk : RegularOn b₀ ∞ (ofFormField k) univ)
    (hs : ∀ q v w, k q v w = k q w v) (hd : ∀ q, Initial.divergence hg k q = 0)
    (hn : ContMDiff I R ∞ n) (p : M) :
    hg.divergence (vector hg k n) p = metricPair (hg.flat p) 0 2 (ofFormField k p) (Hₙ p) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  let a (i) := components e.val 0 1 (dn p) (Fin.elim0,Fin.cons i (Fin.elim0 : Fin 0 → Spatial))
  let D (i j) := components e.val 0 3 (dK p) (Fin.elim0,![i,i,j])
  let K (i j) := components e.val 0 2 (ofFormField k p) (Fin.elim0,![i,j])
  let H (i j) := components e.val 0 2 (Hₙ p) (Fin.elim0,![i,j])
  have he (i j) : hg.flat p (e.val i) (e.val j) = if i = j then 1 else 0 := e.property i j
  have hv (i : Spatial) : e.val.repr (hg.vectorDerivative (vector hg k n) p (e.val i)) i =
      (∑ j, H i j * K i j) + ∑ j, a j * D i j := by
    unfold vector
    rw [← vectorFieldEquiv_covAt b₀ hg.toSmoothMetric isOpen_univ (mem_univ p)
      (regular hg hk hn),DivCurl.vector_component,derivative hg hk hn,
      map_add,Pi.add_apply,combine_components _ (hg.symm p) _ he,combine_components _ (hg.symm p) _ he]
    simp only [insert_basis,sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0,two,three]
    rfl
  have h₀ : (∑ i, ∑ j, a j * D i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum,show (∑ i, D i j) = 0 from momentum hg hk hs hd e j,mul_zero]
  rw [SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e.val,metricPair_ortho he,
    Bochner.sum_rank_two]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (∑ i, e.val.repr (hg.vectorDerivative (vector hg k n) p (e.val i)) i) =
    ∑ i, ∑ j, K i j * H i j
  simp_rw [hv]
  rw [Finset.sum_add_distrib,h₀,add_zero]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end Momentum
end Curvature.ClassicalLapse.Kinetic
