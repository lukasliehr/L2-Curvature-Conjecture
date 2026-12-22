import Curvature.Optical.Planar.Euclidean.Coefficients

/-!
# Scalar multipliers and Fourier block inputs from list coordinates

Keep all the weak equations of a given component on one common
time set. The Fourier block on the second factor commutes with
each coordinate on its own full set of good L² slices.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff slab time coord coordinateLp coordinateLp_apply)
open Sharp.Lists (gradPost)
open Sobolev (L2Class Gradient)
open Fourier.ProductL2 (slice slice_of_ae coe_slice)
attribute [local instance] Sharp.Energy.complete

variable {T : ℝ} (C : Cutoff) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (b : OrthonormalBasis ι ℂ V) (d : OrthonormalBasis κ ℂ W)
    {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V} {h : ℝ × X → W}

def Components (T : ℝ) (v : ℝ × X → V) (g : ℝ × X → Gradient 2 V) : Prop :=
  ∀ i, Sharp.HasM T (coord b i ∘ v) (gradPost ((coord b i).restrictScalars ℝ) ∘ g)

set_option maxHeartbeats 550000 in
theorem of_sliceGradient (hm : AEStronglyMeasurable v (slab T)) (hq : Sharp.Q T v < ⊤)
    (hg : Sharp.Euclidean.SliceGradient T v g) : Components b T v g :=
  fun i => ⟨(coord b i).continuous.comp_aestronglyMeasurable hm,
    (Sharp.Q_coord b i T v).trans_lt hq,
    Sharp.Lists.gradPost_mem ((coord b i).restrictScalars ℝ) hg.mem,
    Sharp.Lists.gradPost_weak ((coord b i).restrictScalars ℝ) hg.weak⟩

omit [FiniteDimensional ℂ W] in
theorem coordinate_slice (hh : MemLp h 2 (slab T)) (j : κ) :
    ∀ᵐ t ∂time T, slice volume (coord d j ∘ h) t = coordinateLp d j (slice volume h t) := by
  filter_upwards [Sharp.memLp_slices hh] with t ht
  apply slice_of_ae
  exact ((coe_slice ht).symm.fun_comp (coord d j)).trans (coordinateLp_apply d j _).symm

theorem coord_bound (hh : MemLp h 2 (slab T)) (j : κ) :
    Bands.fourier C 2 T (coord d j ∘ h) ≤ Bands.fourier C 2 T h := by
  refine ENNReal.tsum_le_tsum fun k => eLpNorm_mono_ae ?_
  filter_upwards [coordinate_slice d hh j] with t ht
  rw [ht,← Sharp.coordinate_project]
  exact Sharp.coordinateLp_norm d j _

omit [FiniteDimensional ℂ V] in
theorem multiplier_components (hT : 0 < T) (hv : Components b T v g)
    (hh : MemLp h 2 (slab T)) (hf : Bands.fourier C 2 T h < ⊤) (i : ι) (j : κ) :
    Scalar C T ((coord b i ∘ v) * (coord d j ∘ h))
      (ENNReal.ofReal multiplierCost * (eLpNorm g 2 (slab T) + Sharp.Q T v) *
        Bands.fourier C 2 T h) := by
  have hb := coord_bound C d hh j
  exact (scalar_multiplier C hT (hv i) ((coord d j).comp_memLp' hh) (hb.trans_lt hf)).mono
    (mul_le_mul' (mul_le_mul_right (Sharp.Lists.coord_gradient b i T v g) _) hb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ V] in
theorem complex_multiplier (β : V →L[ℂ] W →L[ℂ] E) (hT : 0 < T)
    (hv : Components b T v g) (hh : MemLp h 2 (slab T)) (hf : Bands.fourier C 2 T h < ⊤) :
    let F := fun z => β (v z) (h z)
    Output T F ∧ Bands.fourier C ⊤ T (Sharp.primitive T F) ≤
      ENNReal.ofReal (mass b d β * multiplierCost) *
        (eLpNorm g 2 (slab T) + Sharp.Q T v) * Bands.fourier C 2 T h := by
  intro F
  rw [ENNReal.ofReal_mul (mass_nonneg b d β),mass_eq,mul_assoc,mul_assoc,
    ← mul_assoc (ENNReal.ofReal multiplierCost)]
  exact assemble hT (coeff b d β)
    (fun ij => multiplier_components C b d hT hv hh hf ij.1 ij.2)
    (fun z => bilinear b d β (v z) (h z))

end Curvature.Optical.Planar.Euclidean
