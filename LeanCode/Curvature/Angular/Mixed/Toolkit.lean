import Curvature.Angular.Forms
import Curvature.Angular.Product
import Curvature.Angular.Rotations.Polynomial

/-!
# Real angular coefficients and integrable products

The $L^2$ inputs in Lemma 80.63 (`st:p1-sphere:density`) can be arbitrary
representatives. The rotation coefficients span the tangent plane and
preserve squared lengths there, including at a pole of one of the rotations.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

/-- Multiply two scalar $L^2$ representatives by a continuous kernel.
The kernel is bounded on the compact product. -/
theorem integrable_mul_kernel {a b : Sphere → ℝ} (ha : MemLp a 2 σ) (hb : MemLp b 2 σ)
    {K : Sphere × Sphere → ℝ} (hK : Continuous K) :
    Integrable (fun p => a p.1 * b p.2 * K p) pairMeasure := by
  have hi : Integrable (fun p => a p.1 * b p.2) pairMeasure := by
    refine (product_integral ha hb).1.mono' (ha.1.comp_fst.mul hb.1.comp_snd) ?_
    exact .of_forall fun p => (norm_mul _ _).le
  exact (memLp_one_iff_integrable.mpr hi).integrable_mul
    (hK.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) pairMeasure)

theorem IsPoly.memLp {f : Space → ℝ} (hf : IsPoly f) :
    MemLp (fun z : Sphere => f z) 2 σ :=
  (hf.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sphere_real_lpNorm_sq {a : Sphere → ℝ} (ha : MemLp a 2 σ) :
    lpNorm a 2 σ ^ 2 = ∫ z, a z ^ 2 ∂σ := by
  simp only [lpNorm_two_sq_eq_integral ha, Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz on the two scalar functions. -/
theorem abs_integral_mul_le {a b : Sphere → ℝ} (ha : MemLp a 2 σ) (hb : MemLp b 2 σ) :
    |∫ z, a z * b z ∂σ| ≤ lpNorm a 2 σ * lpNorm b 2 σ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm ha.1, toReal_eLpNorm hb.1,
    Real.norm_eq_abs] at h
  convert h using 2
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z hza hzb
  rw [hza, hzb, Real.inner_apply, mul_comm]

def angularCoeff (X : Sphere → Space) (i : Fin 3) (z : Sphere) : ℝ := ⟪X z, V i z⟫

variable {X : Sphere → Space}

theorem angularCoeff_memLp (hX : MemLp X 2 σ) (i : Fin 3) :
    MemLp (angularCoeff X i) 2 σ := by
  have hV : Continuous (V i) := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (isPoly_V i j).continuous)
  refine hX.mono (hX.1.inner (𝕜 := ℝ) (hV.comp continuous_subtype_val).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ j, ⟪X z, V j z⟫ ^ 2 :=
      Finset.single_le_sum (f := fun j => ⟪X z, V j z⟫ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ ‖X z‖ ^ 2 := by rw [V_energy]; exact sub_le_self _ (sq_nonneg _)

theorem angularCoeff_expansion (ht : Tangent (𝕜 := ℝ) X) :
    ∀ᵐ z ∂σ, X z = ∑ i, angularCoeff X i z • V i z := by
  unfold Tangent at ht
  filter_upwards [ht] with z hz
  apply tangent_expansion
  rwa [real_inner_comm]

theorem angularCoeff_energy (hX : MemLp X 2 σ) (ht : Tangent (𝕜 := ℝ) X) :
    ∑ i, lpNorm (angularCoeff X i) 2 σ ^ 2 = lpNorm X 2 σ ^ 2 := by
  simp_rw [sphere_real_lpNorm_sq (angularCoeff_memLp hX _)]
  rw [← integral_finsetSum _ (fun i _ => (angularCoeff_memLp hX i).integrable_sq),
    lpNorm_two_sq_eq_integral hX]
  apply integral_congr_ae
  unfold Tangent at ht
  filter_upwards [ht] with z hz
  exact (tangent_energy z (X z) (by rwa [real_inner_comm])).symm

end Curvature.Angular
