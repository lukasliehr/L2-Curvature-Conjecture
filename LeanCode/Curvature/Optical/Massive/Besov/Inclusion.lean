import Curvature.Optical.Massive.Arrays.Time.Complex
import Curvature.Optical.Massive.Data.Slices

/-!
# Fourier norms of the included component fields

Any constant real-linear isometry from a complex block into a finite
real list commutes with the common real symbols. Thus the Fourier
norm on the input or the output can use either the fixed block or
its included list.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff project realProject)
open Sobolev (L2Class Gradient)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae coe_slice)
attribute [local instance] InnerProductSpace.complexToReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : ℝ} {q : Mode} (χ : Cutoff)

theorem mem_admissible {W : Type*} [NormedAddCommGroup W]
    {f : Time s × X → W} (hf : MemLp f 2 ((intervalMeasure s).prod volume)) :
    Admissible .two f (slice volume f) := by
  apply Admissible.of_two hf.1
  have he := hf.coeFn_toLp
  filter_upwards [Fourier.ProductL2.slice_mem (Lp.stronglyMeasurable (hf.toLp f))
    (Lp.memLp (hf.toLp f)),Measure.ae_ae_eq_curry_of_prod he] with t ht ht'
  exact ht.ae_eq ht'

variable (J : E →ₗᵢ[ℝ] V)

def include₂ := J.toContinuousLinearMap.compLpL 2 (volume : Measure X)

omit [CompleteSpace E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] in
theorem include₂_ae (u : L2Class 2 E) : ⇑(include₂ J u) =ᵐ[volume] fun x => J (u x) :=
  J.toContinuousLinearMap.coeFn_compLpL u

omit [CompleteSpace E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] in
theorem include₂_norm (u : L2Class 2 E) : ‖include₂ J u‖ₑ = ‖u‖ₑ := by
  rw [Lp.enorm_def,Lp.enorm_def]
  exact eLpNorm_congr_enorm_ae ((include₂_ae J u).mono fun _ he =>
    (congrArg enorm he).trans (J.enorm_map _))

theorem project_include (j : ℕ) (u : L2Class 2 E) :
    realProject χ j (include₂ J u) = include₂ J (project χ j u) := by
  rw [Arrays.project_realification]
  exact Arrays.project_map χ J.toContinuousLinearMap j u

theorem Xq_include {f : Time s × X → E} {u : Time s → L2Class 2 E}
    (hu : Admissible q f u) :
    Xq χ q (J ∘ f) = complexX χ q u := by
  have hh : Admissible q (J ∘ f) (fun t => include₂ J (u t)) := by
    refine admissible_iff.mpr ⟨J.continuous.comp_aestronglyMeasurable hu.joint,?_⟩
    exact (admissible_iff.mp hu).2.mono fun t ht =>
      (include₂_ae J (u t)).trans (ht.fun_comp J)
  rw [Xq_eq χ hh]
  simp only [realX,complexX,project_include,include₂_norm]

theorem Xq_complex {f : Time s × X → E} {u : Time s → L2Class 2 E} (hu : Admissible q f u) :
    Xq χ q f = complexX χ q u :=
  (Xq_eq χ hu).trans (Arrays.complexX_eq_realX χ q u).symm

/-- Apply the same inclusion to each added covector component. -/
def gradientInclusion : Gradient 2 E →ₗᵢ[ℝ] Gradient 2 V where
  toFun u := WithLp.toLp 2 fun i => J (u i)
  map_add' u v := PiLp.ext fun i => map_add J (u i) (v i)
  map_smul' c u := PiLp.ext fun i => map_smul J c (u i)
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq u]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ (2:ℕ)) (J.norm_map (u i))

end Curvature.Optical.Massive.Besov
