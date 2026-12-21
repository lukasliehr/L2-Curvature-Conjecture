import Curvature.Geometry.SpatialScaling
import Curvature.Geometry.ObserverScaling
import Curvature.Geometry.ObserverSize
import Curvature.Geometry.CurvatureScaling
import Curvature.Geometry.JetScaling

/-!
# Scaling ordered tensor lengths and extended L² norms

For `st:sequence:scaling` all three tensor lengths acquire the same
power of the length scale. The volume is always the three-dimensional
volume of the integration domain. No finiteness of an integral is used.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Scaling

variable {r : ℝ}

/-- The shared square-integral calculation keeps the equality valid
when either of the two norms is infinite. -/
theorem l2_of_length {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z}
    (hr : 0 < r) (hμ : ν = ENNReal.ofReal ((r ^ 3)⁻¹) • μ) (k : ℕ) (A : Set Z)
    {f f' : Z → ℝ} (he : ∀ x, f' x = r ^ (2+k) * f x) :
    eLpNorm f' 2 (ν.restrict A) =
      ENNReal.ofReal (r ^ ((k:ℝ) + 1/2)) * eLpNorm f 2 (μ.restrict A) := by
  rw [hμ,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp), ENNReal.toReal_ofNat]
  refine Eq.trans ?_ (SpatialScaling.square_integral_order μ A (fun x => ‖f x‖ₑ ^ (2:ℝ)) hr k)
  apply congrArg (· ^ (1/2:ℝ))
  refine lintegral_congr fun x => ?_
  rw [he x, enorm_mul, Real.enorm_of_nonneg (pow_pos hr _).le, ENNReal.rpow_two,
    ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (pow_pos hr _).le, ← pow_mul,
    show (2 + k) * 2 = 2*k + 4 by omega]

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {g : BilinearField I M}
    {x : M} {d : ℕ}

theorem tensorNorm_scale (hg : IsRiemannian I g) (hr : 0 < r)
    (hh : IsRiemannian I ((r ^ 2)⁻¹ • g)) (F : Tensor (TangentSpace I x) 0 d) :
    hh.tensorNorm F = r ^ d * hg.tensorNorm F := by
  letI := tangent_finite I x
  simpa only [one_smul, one_mul, IsRiemannian.tensorNorm] using Tensor.metricNorm_scale (L := hg.flat x)
    (L' := hh.flat x) hr zero_le_one (fun _ _ => rfl) F

theorem observerNorm_scale (hg : IsLorentzian I g) (hr : 0 < r)
    (hh : IsLorentzian I ((r ^ 2)⁻¹ • g)) {T : TangentSpace I x} (ht : g x T T = -1)
    (F : Tensor (TangentSpace I x) 0 d) :
    hh.observerNorm (T := r • T) (IsLorentzian.scaled_unit_on_fibre hr ht (fun _ _ => rfl)) F =
      r ^ d * hg.observerNorm ht F := by
  simpa only [one_smul, one_mul] using
    hg.observerNorm_rescale hh hr ht (fun _ _ => rfl) zero_le_one F

end Pointwise

section Spatial

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {g : BilinearField 𝓘(ℝ,E) M}
    (b : OrthonormalBasis (Fin 3) ℝ E) (hg : IsRiemannian 𝓘(ℝ,E) g) (hr : 0 < r)
    (hh : IsRiemannian 𝓘(ℝ,E) ((r ^ 2)⁻¹ • g))

local notation "I" => 𝓘(ℝ,E)

include hr in
/-- The intrinsic part of (a) is independent of any embedding. -/
theorem intrinsic :
    SameConnection I ((r ^ 2)⁻¹ • g) g ∧
    hh.vectorDerivative = hg.vectorDerivative ∧
    hh.ricciJet 0 = hg.ricciJet 0 ∧
    hh.volumeMeasure b = ENNReal.ofReal ((r^3)⁻¹) • hg.volumeMeasure b ∧
    (∀ x y : M, hh.edist x y = ENNReal.ofReal r⁻¹ * hg.edist x y) ∧
    ∀ x : M, ∀ d : ℕ, ∀ F : Tensor (TangentSpace I x) 0 d,
      hh.tensorNorm F = r ^ d * hg.tensorNorm F := by
  obtain ⟨hc,hd,_,_,hR⟩ := hg.connection_scaling (by positivity : 0 < (r ^ 2)⁻¹)
  exact ⟨hc,hd,hR,SpatialScaling.volume_scale b hg.toSmoothMetric hr,
    SpatialScaling.edist_scale hg hr hh, fun _ _ => tensorNorm_scale hg hr hh⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
include hr in
theorem second_jet_scale (ha : HasChartExtensions I I (id : M → M))
    {K K' : Tensor.Field E M 0 2}
    (hK : Coarea.RegularTensor I b.toBasis ∞ K) (hK' : Coarea.RegularTensor I b.toBasis ∞ K')
    (he : K' = r⁻¹ • K) (j : ℕ) :
    (Cap.jets ha hh.toSmoothMetric hK' j).val = r⁻¹ • (Cap.jets ha hg.toSmoothMetric hK j).val := by
  subst K'
  exact Cap.jets_smul ha hg.toSmoothMetric hh.toSmoothMetric
    (sameConnection_scale g (by positivity)) hK _ j

include hr in
/-- The intrinsic second form has two slots before taking j+1
derivatives. Its scalar tensor factor is the reciprocal length. -/
theorem second_scaling (ha : HasChartExtensions I I (id : M → M))
    {K K' : Tensor.Field E M 0 2}
    (hK : Coarea.RegularTensor I b.toBasis ∞ K) (hK' : Coarea.RegularTensor I b.toBasis ∞ K')
    (he : K' = r⁻¹ • K) (j : ℕ) (A : Set M) :
    eLpNorm (fun x => hh.tensorNorm ((Cap.jets ha hh.toSmoothMetric hK' (j+1)).val x))
      2 ((hh.volumeMeasure b).restrict A) =
      ENNReal.ofReal (r ^ ((j:ℝ) + 1/2)) *
      eLpNorm (fun x => hg.tensorNorm ((Cap.jets ha hg.toSmoothMetric hK (j+1)).val x))
        2 ((hg.volumeMeasure b).restrict A) := by
  refine l2_of_length hr (SpatialScaling.volume_scale b hg.toSmoothMetric hr) j A fun x => ?_
  have h := second_jet_scale b hg hr hh ha hK hK' he (j+1)
  letI := tangent_finite I x
  rw [h,Pi.smul_apply,IsRiemannian.tensorNorm,
    Tensor.metricNorm_scale (L := hg.flat x) hr (inv_pos.mpr hr).le (fun _ _ => rfl)]
  rw [show r⁻¹ * r ^ (2 + (j+1)) = r ^ (2+j) from
    (congrArg (r⁻¹ * ·) (pow_succ' r (2+j))).trans (inv_mul_cancel_left₀ hr.ne' _)]
  rfl

end Spatial

end Curvature.Scaling
