import Curvature.Sequence.InitialHierarchy.Current

/-!
# Sharp dimension factor in the adjacent-order bound

Lemma `st:remainder-flux:initial-hierarchy`. In the first sum each
old tuple occurs once per direction. In the trace it occurs three
times, while only diagonal entries of the second derivative appear.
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

private theorem trace_bound {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (w : Spatial → Spatial → ι → ℝ) :
    |∑ i, ∑ J, f J * w i i J| ^ 2 ≤ 3 * (∑ J, f J ^ 2) * ∑ i, ∑ j, ∑ J, w i j J ^ 2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Spatial × ι => f z.2)
    (fun z => w z.1 z.1 z.2)
  simp only [Fintype.sum_prod_type, Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,show Fintype.card Spatial = 3 by rfl,Nat.cast_ofNat] at hh
  rw [sq_abs]
  refine hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  exact Finset.single_le_sum (f := fun j => ∑ J, w i j J ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {p : M} {d : ℕ}
    {F : Field X M 0 d}

local notation "dF" => covariantDerivative b₀ hg.toSmoothMetric F
local notation "ddF" => covariantDerivative b₀ hg.toSmoothMetric dF

theorem current_bound (F : Field X M 0 d) (p : M) :
    √(g p (current hg F p) (current hg F p)) ≤
      hg.tensorNorm (F p) * hg.tensorNorm (covariantDerivative b₀ hg.toSmoothMetric F p) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  let V := current hg F p
  change √((g p).toBilinForm V V) ≤ _
  rw [e.property.squared]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow,hg.covariant_square_ortho e.val e.property,
    hg.covariant_square_ortho e.val e.property,sum_tuples_succ,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold V
  rw [current_component]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem divergence_bound (hF : RegularOn b₀ ∞ F univ) (p : M) :
    hg.tensorNorm (dF p) ^ 2 ≤ hg.divergence (current hg F) p +
      √3 * (hg.tensorNorm (F p) * hg.tensorNorm (ddF p)) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  let f (J : Fin d → Spatial) := components e.val 0 d (F p) (Fin.elim0,J)
  let w (i j : Spatial) (J : Fin d → Spatial) :=
    components e.val 0 (d+2) (ddF p) (Fin.elim0,Fin.cons i (Fin.cons j J))
  have hh : |∑ i, ∑ J, f J * w i i J| ≤ √3 * (hg.tensorNorm (F p) * hg.tensorNorm (ddF p)) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),mul_pow,
      hg.covariant_square_ortho e.val e.property,hg.covariant_square_ortho e.val e.property,
      sum_tuples_succ]
    simp_rw [sum_tuples_succ]
    rw [← mul_assoc]
    exact trace_bound f w
  rw [current_divergence hg hF e,add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hh))

end Curvature.Sequence.InitialHierarchy
