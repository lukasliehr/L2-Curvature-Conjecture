import Curvature.DivCurl.Recovery
import Curvature.Introduction.Development.Datum.Constraints

/-!
# The low order on one complete hypersurface

For `st:fd206-1:leaf-recovery`, the spatial datum uses the actual
induced metric and second form. The zeroth Ricci jet and the derivative
of the second form agree with the two tensors of the div–curl bound.
Only this low-order argument needs the finite second norm of k.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

universe u v
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace H Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [T2Space M] [SecondCountableTopology M]

omit [T2Space M] [SecondCountableTopology M] in
theorem trace_initial (x : M) : Initial.trace h.spatial h.k x = 0 := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim x
  have he : Matrix.of (fun i j => h.spatial.flat x (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact e.property i j
  rw [Initial.trace_components _ _ e.val, Initial.inverseGram, he, inv_one]
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using! h.k_trace x e

/-- This construction needs neither an end nor any finite norms. -/
def inducedData [ConnectedSpace M] (hc : h.spatial.LengthComplete) : MaximalData.{u} where
  M := M
  g := inducedField I J j g
  metric := h.spatial
  complete := hc
  k := h.k
  regular := (Tensor.regularOn_ofFormField_iff _).mp (h.k_smooth Initial.basis)
  symmetric := h.second_symmetric
  constraints := fun x => ⟨h.trace_initial x,h.initial_divergence x,h.scalar_eq_kLength_sq x⟩

omit [T2Space M] [SecondCountableTopology M] in
theorem ricci_zeroth : h.spatial.ricciJetTensor 0 = h.ricciTensor := by
  funext p
  letI := tangent_finite I p
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  apply (Tensor.components e.val 0 2).injective
  funext ⟨i,k⟩
  rw [components_eq_evaluate,← covariant_apply,SmoothMetric.ricciJetTensor,
    LinearEquiv.apply_symm_apply,components_eq_evaluate,ricciTensor,Tensor.ofFormField,
    ofBilinear_apply]
  rfl

variable [mM : MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
theorem intrinsic_zero :
    h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea 0 =
      h.spatial.tensorLp b₀ 2 univ h.ricciTensor + h.spatial.tensorLp b₀ 2 univ h.dkTensor := by
  rw [← h.spatialSum_eq,spatialSum,Finset.sum_range_one,h.ricci_zeroth,dk_eq]

theorem low_recovery {K : ℝ} (_hK : 0 ≤ K) (c : h.spatial.CutoffSequence)
    (hk : h.spatial.tensorLp b₀ 2 univ h.kTensor < ⊤)
    (hW : h.WSize b₀ 0 2 ≤ ENNReal.ofReal K) :
    h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea 0 +
      h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 ≤ ENNReal.ofReal (11 * K) := by
  obtain ⟨h₁,h₂,_⟩ := h.divcurl_spacetime b₀ ((h.kMemL2_iff_finite b₀).mpr hk) ⟨c⟩
  rw [h.WSize_zero] at hW
  rw [h.intrinsic_zero,add_assoc,add_comm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 11),
    ENNReal.ofReal_ofNat]
  exact h₁.trans (h₂.trans (mul_le_mul_right hW _))

theorem input_recovery {m : ℕ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (c : h.spatial.CutoffSequence) (hk : h.spatial.tensorLp b₀ 2 univ h.kTensor < ⊤)
    (hW : h.WSize b₀ 0 2 ≤ ENNReal.ofReal K)
    (hw : ∑ i ∈ Finset.range (m+1), h.WSize b₀ i 2 ≤ ENNReal.ofReal B) :
    h.inputSize m ≤ ENNReal.ofReal (11*K+B) := by
  have hh := h.low_recovery hK c hk hW
  rw [h.intrinsic_zero,add_assoc] at hh
  rw [inputSize,ENNReal.ofReal_add (by positivity) hB]
  exact add_le_add (le_add_self.trans hh) hw

end Curvature.DivCurl.MaximalVacuum
