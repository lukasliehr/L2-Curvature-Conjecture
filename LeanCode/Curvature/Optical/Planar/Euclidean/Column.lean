import Curvature.Optical.Planar.Euclidean.Scalar

/-!
# Multiplying scalar L² paths by fixed output vectors

Each column commutes with the real-symbol Fourier blocks. The
individual projected suprema therefore sum with exactly the norm
of the column, with no bound depending on the interval.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff time project coordinateLp coordinateLp_apply coordinate_project)
open Sobolev (L2Class)
open Fourier.ProductL2 (slice)
open Sharp.ProductEnvelope (Plane)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (C : Cutoff)

def column (v : E) : Plane →L[ℂ] L2Class 2 E :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 volume

theorem column_ae (v : E) (x : Plane) :
    ⇑(column v x) =ᵐ[volume] fun y => x y • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL x

theorem column_norm (v : E) (x : Plane) : ‖column v x‖ₑ ≤ ‖v‖ₑ * ‖x‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg v)]
  apply ENNReal.ofReal_le_ofReal
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [column_ae v x] with y hy
  rw [hy,norm_smul,mul_comm]

theorem column_coord (b : OrthonormalBasis ι ℂ E) (i : ι) (v : E) (x : Plane) :
    coordinateLp b i (column v x) = b.repr v i • x := by
  apply Lp.ext
  filter_upwards [coordinateLp_apply b i (column v x),column_ae v x,Lp.coeFn_smul (b.repr v i) x]
    with y he hy h
  rw [he,hy,h,map_smul,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

variable [FiniteDimensional ℂ E]
attribute [local instance] Sharp.Energy.complete

theorem project_column (j : ℕ) (v : E) (x : Plane) :
    project C j (column v x) = column v (project C j x) := by
  let b := stdOrthonormalBasis ℂ E
  have he (i) : coordinateLp b i (project C j (column v x)) =
      coordinateLp b i (column v (project C j x)) := by
    rw [coordinate_project,column_coord,column_coord,map_smul]
  apply Lp.ext
  have ha (i) : ∀ᵐ y ∂volume,
      b.repr (project C j (column v x) y) i = b.repr (column v (project C j x) y) i := by
    have hh := coordinateLp_apply b i (project C j (column v x))
    rw [he i] at hh
    exact hh.symm.trans (coordinateLp_apply b i _)
  filter_upwards [ae_all_iff.mpr ha] with y hy using b.repr.injective (PiLp.ext hy)

def vector (v : ι → E) (U : ι → Sharp.Path T) (t : Icc 0 T) :=
  ∑ i, column (v i) (U i t)

omit [FiniteDimensional ℂ E] in
theorem vector_continuous (v : ι → E) (U : ι → Sharp.Path T) :
    Continuous (vector v U) :=
  continuous_finsetSum _ fun i _ => (column (v i)).continuous.comp (U i).continuous

theorem vector_bound (v : ι → E) (U : ι → Sharp.Path T) (j : ℕ) (t : Icc 0 T) :
    ‖project C j (vector v U t)‖ₑ ≤
      ∑ i, ‖v i‖ₑ * ‖Sharp.projectPath C j (U i)‖ₑ := by
  rw [vector,map_sum]
  refine enorm_sum_le_of_le _ (fun i _ => ?_)
  rw [project_column]
  exact (column_norm _ _).trans (mul_le_mul_right
    (enorm_le_iff_norm_le.mpr ((Sharp.projectPath C j (U i)).norm_coe_le_norm t)) _)

theorem vector_sum (hT : 0 < T) (v : ι → E) (U : ι → Sharp.Path T) {A : ℝ≥0∞}
    (hu : ∀ i, Sharp.B C (Sharp.pathData (U i)) ≤ A) {F : ℝ × X → E}
    (he : ∀ t : Icc 0 T, slice volume F t.val = vector v U t) :
    Bands.fourier C ⊤ T F ≤ (∑ i, ‖v i‖ₑ) * A := by
  have hb (j : ℕ) : eLpNorm (fun t => project C j (slice volume F t)) ⊤ (time T) ≤
      ∑' i, ‖v i‖ₑ * ‖Sharp.projectPath C j (U i)‖ₑ := by
    rw [tsum_fintype]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [he ⟨t,ht⟩]
    exact vector_bound C v U j _
  refine (ENNReal.tsum_le_tsum hb).trans ?_
  rw [ENNReal.tsum_comm,tsum_fintype,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.tsum_mul_left,← Sharp.pathData_B C hT]
  exact mul_le_mul_right (hu i) _

end Curvature.Optical.Planar.Euclidean
