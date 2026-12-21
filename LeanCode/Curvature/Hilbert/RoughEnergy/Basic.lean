import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.DivCurl.Recovery.Current.Contraction

/-!
# The rough Laplacian in the spatial tensor convention

For `st:hilbert-b:commuted` and `st:fd006-1:rough-energy`, trace
the first two slots of the iterated covariant derivative. On scalars
the sign and normalization agree with the divergence of the gradient.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X volumeMeasure laplacian)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {d : ℕ} {T : Field X M 0 d}

def rough (T : Field X M 0 d) : Field X M 0 d :=
  fun p => tracePair (hg.flat p)
    (covariantDerivative b₀ hg.toSmoothMetric (covariantDerivative b₀ hg.toSmoothMetric T) p)

theorem rough_regular (hT : RegularOn b₀ ∞ T univ) :
    RegularOn b₀ ∞ (rough hg T) univ :=
  (hg.smooth_raiseSlot b₀ (0 : Fin 1) (0 : Fin (d+1)).succ
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
      (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT))).contract 0 0

local notation "dT" => covariantDerivative b₀ hg.toSmoothMetric T
local notation "ddT" => covariantDerivative b₀ hg.toSmoothMetric dT

theorem rough_components (e : Frame hg x) (T : Field X M 0 d) (J : Fin d → Spatial) :
    components e.val 0 d (rough hg T x) (Fin.elim0,J) =
      ∑ i, components e.val 0 (d+2)
        (covariantDerivative b₀ hg.toSmoothMetric (covariantDerivative b₀ hg.toSmoothMetric T) x)
        (Fin.elim0,Fin.cons i (Fin.cons i J)) := by
  have he : Matrix.of (fun i j => hg.flat x (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property i j
  rw [rough,tracePair_components _ e.val (hg.symm x),he,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem rough_eq_sum (e : Frame hg x) (T : Field X M 0 d) :
    rough hg T x =
      ∑ i, Tensor.insert 0 (e.val i) (Tensor.insert 0 (e.val i)
        (covariantDerivative b₀ hg.toSmoothMetric (covariantDerivative b₀ hg.toSmoothMetric T) x)) := by
  apply (components e.val _ _).injective
  funext ⟨i,J⟩
  rw [Subsingleton.elim i Fin.elim0,rough_components hg e,map_sum,Finset.sum_apply]
  simp only [insert_basis]

theorem rough_scalar {w : M → ℝ} (hw : ContMDiff I ℝ₀ ∞ w) :
    rough hg (scalar X w) = scalar X (laplacian hg w) := by
  funext p
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  apply (scalarEquiv _).injective
  rw [← scalar_component e.val _ Fin.elim0 Fin.elim0,rough_components hg e,scalar,
    LinearEquiv.apply_symm_apply,Green.LogLapse.frame_hessian hg hw e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Fin.cons i (α := fun _ => Spatial) (Fin.cons i (α := fun _ => Spatial) Fin.elim0) =
      ![i,i] := by
    funext j
    fin_cases j <;> rfl
  rw [hi]
  rfl

end Curvature.Hilbert
