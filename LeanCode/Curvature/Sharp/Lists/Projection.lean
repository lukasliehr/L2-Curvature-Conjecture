import Curvature.Sharp.Resolution.Data
import Curvature.Sharp.PlaneAction

/-!
# Scalar projections of plane and slab lists

Components in arbitrary orthonormal bases commute with the
block maps and with time integration on integrable sections.
Projection is contractive in the extended mixed and block norms.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (i : ι) (C : Cutoff)
    {T s : ℝ}

theorem coord_norm (v : E) : ‖coord b i v‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le (b.repr v) i).trans_eq (b.repr.norm_map _)

theorem eLpNorm_coord {A : Type*} [MeasurableSpace A] (μ : Measure A) (q : ℝ≥0∞)
    (u : A → E) : eLpNorm (coord b i ∘ u) q μ ≤ eLpNorm u q μ :=
  eLpNorm_mono fun _ => coord_norm b i _

theorem tx_coord (T : ℝ) (q p : ℝ≥0∞) (u : ℝ × X → E) :
    tx T q p (coord b i ∘ u) ≤ tx T q p u := by
  refine eLpNorm_mono_enorm fun t => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact eLpNorm_coord b i volume p (fun x => u (t,x))

theorem xt_coord (T : ℝ) (p q : ℝ≥0∞) (u : ℝ × X → E) :
    xt T p q (coord b i ∘ u) ≤ xt T p q u := by
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact eLpNorm_coord b i (time T) q (fun t => u (t,x))

theorem Q_coord (T : ℝ) (u : ℝ × X → E) : Q T (coord b i ∘ u) ≤ Q T u :=
  xt_coord b i T _ _ u

theorem hSize_coord (s : ℝ) (h : X → E) : hSize s (coord b i ∘ h) ≤ hSize s h := by
  refine eLpNorm_mono fun ξ => ?_
  rw [Function.comp_apply,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (coord_norm b i _) (norm_nonneg _)

def coordinateD (T : ℝ) : D T E →L[ℂ] D T ℂ := (coordinateH b i (-2)).compLpL 1 (time T)

theorem coordinateD_ae (h : D T E) :
    ⇑(coordinateD b i T h) =ᵐ[time T] fun t => coordinateH b i (-2) (h t) :=
  (coordinateH b i (-2)).coeFn_compLpL (p := 1) (μ := time T) h

variable [CompleteSpace E]

theorem coord_integral {A : Type*} [MeasurableSpace A] {μ : Measure A} {u : A → E}
    (hu : Integrable u μ) :
    coord b i (∫ t, u t ∂μ) = ∫ t, coord b i (u t) ∂μ :=
  ((coord b i).integral_comp_comm hu).symm

theorem coordinate_block (j : ℕ) (f : H s E) :
    coordinateLp b i (block C j f) = block C j (coordinateH b i s f) :=
  (p_symbol C s j).coordinate b i f

theorem coordinate_enlarged (N j : ℕ) (f : H s E) :
    coordinateLp b i (enlarged C N j f) = enlarged C N j (coordinateH b i s f) :=
  (wide_symbol C s N j).coordinate b i f

theorem coordinate_project (j : ℕ) (u : L2Class 2 E) :
    coordinateLp b i (project C j u) = project C j (coordinateLp b i u) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (coordinateLp b i (project C j u)) = 𝓕 (project C j (coordinateLp b i u))
  rw [coordinate_fourier]
  refine Lp.ext ((coordinateLp_apply b i _).trans
    (EventuallyEq.trans ?_ (project_fourier C j (coordinateLp b i u)).symm))
  rw [coordinate_fourier]
  filter_upwards [project_fourier C j u,coordinateLp_apply b i (𝓕 u)] with ξ hu hi
  rw [hu,hi,← Complex.coe_smul,map_smul,PiLp.smul_apply,Complex.coe_smul]

theorem blockSize_coord (q : ℝ≥0∞) (h : D T E) (j : ℕ) :
    blockSize C q (coordinateD b i T h) j ≤ blockSize C q h j := by
  refine eLpNorm_mono_ae ?_
  filter_upwards [coordinateD_ae b i h] with t ht
  rw [ht,← coordinate_block]
  exact coordinateLp_norm b i _

theorem besov_coord (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : D T E) :
    besov C q s a (coordinateD b i T h) ≤ besov C q s a h := by
  refine eLpNorm_mono_enorm fun j => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact mul_le_mul_right (blockSize_coord b i C q h j) _

theorem spatialBesov_coord (f : H s E) :
    spatialBesov C (coordinateH b i s f) ≤ spatialBesov C f := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← coordinate_block]
  exact enorm_le_iff_norm_le.mpr (coordinateLp_norm b i _)

end Curvature.Sharp
