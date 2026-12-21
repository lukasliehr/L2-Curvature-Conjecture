import Curvature.Hilbert.ManifoldEnergy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Holder

/-!
# The energy inverse as a continuous linear map

For `st:green:operator`, the compact test inequality gives a bounded
embedding in L⁶. Pair its image with a real source in L⁶ᐟ⁵ and apply
the inverse real Riesz isometry. The zero space and zero Sobolev
constant are allowed.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

scoped instance : Fact (1 ≤ (6/5 : ℝ≥0∞)) :=
  ⟨(ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inr (by simp))).mpr (by norm_num)⟩

scoped instance : ENNReal.HolderConjugate (6/5) 6 :=
  ENNReal.HolderConjugate.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩

abbrev Source (hg : IsRiemannian I g) := Lp ℝ (6/5) (volumeMeasure hg)

variable (h : SobolevBound hg S)

def rhs : Source hg →L[ℝ] StrongDual ℝ (Space h) :=
  (ContinuousLinearMap.compL ℝ (Space h) (Lp ℝ 6 (volumeMeasure hg)) ℝ).flip
    (EnergySpace.valueL (data hg (frame hg) h)) ∘L
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volumeMeasure hg) (6/5) 6

theorem rhs_apply (f : Source hg) (v : Space h) :
    rhs h f v = ∫ x, f x * v.value x ∂volumeMeasure hg := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volumeMeasure hg) (6/5) 6 f v.value = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

theorem rhs_pair (f : Source hg) (v : Space h) {F G : M → ℝ}
    (hf : F =ᵐ[volumeMeasure hg] f) (hv : G =ᵐ[volumeMeasure hg] v.value) :
    Integrable (fun x => F x * G x) (volumeMeasure hg) ∧
    rhs h f v = (∫ x, F x * G x ∂volumeMeasure hg) ∧
    (∫ x, |F x * G x| ∂volumeMeasure hg) ≤ ‖f‖ * ‖v.value‖ := by
  obtain ⟨_,_,hi,_,he,hb⟩ := scalar_pairing
    (by simpa only [inv_one] using ENNReal.HolderTriple.inv_add_inv_eq_inv (6/5) 6 1) hf hv
  exact ⟨hi,(rhs_apply h f v).trans (integral_congr_ae (hf.mul hv).symm),he.trans_le hb⟩

theorem rhs_bound (f : Source hg) : ‖rhs h f‖ ≤ S * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.1 (norm_nonneg _))
  intro v
  obtain ⟨_,he,hb⟩ := rhs_pair h f v EventuallyEq.rfl EventuallyEq.rfl
  rw [he,mul_assoc,mul_left_comm S]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact hb.trans (mul_le_mul_of_nonneg_left v.sobolev (norm_nonneg _))

def inverse : Source hg →L[ℝ] Space h :=
  (InnerProductSpace.toDual ℝ (Space h)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    rhs h

theorem inverse_pair (f : Source hg) (v : Space h) :
    ⟪inverse h f,v⟫ = ∫ x, f x * v.value x ∂volumeMeasure hg := by
  change ⟪(InnerProductSpace.toDual ℝ (Space h)).symm (rhs h f),v⟫ = _
  rw [InnerProductSpace.toDual_symm_apply,rhs_apply]

theorem inverse_energy (f : Source hg) (v : Space h) :
    (∫ x, g x (raised (inverse h f) x) (raised v x) ∂volumeMeasure hg) =
      ∫ x, f x * v.value x ∂volumeMeasure hg := by
  rw [← energy_pair,inverse_pair]

theorem inverse_norm (f : Source hg) : ‖inverse h f‖ ≤ S * ‖f‖ := by
  change ‖(InnerProductSpace.toDual ℝ (Space h)).symm (rhs h f)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact rhs_bound h f

theorem inverse_differential (f : Source hg) :
    ‖(inverse h f).differential‖ ≤ S * ‖f‖ := inverse_norm h f

theorem norm_inverse_le : ‖inverse h‖ ≤ S :=
  (inverse h).opNorm_le_bound h.1 (inverse_norm h)

theorem inverse_unique (f : Source hg) (u : Space h)
    (hu : ∀ v : Space h, (∫ x, g x (raised u x) (raised v x) ∂volumeMeasure hg) =
      ∫ x, f x * v.value x ∂volumeMeasure hg) :
    u = inverse h f := by
  apply (InnerProductSpace.toDual ℝ (Space h)).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,
    inverse_pair,energy_pair]
  exact hu v

theorem inverse_symm (f k : Source hg) :
    (∫ x, k x * (inverse h f).value x ∂volumeMeasure hg) =
      ∫ x, f x * (inverse h k).value x ∂volumeMeasure hg := by
  rw [← inverse_pair,← inverse_pair,real_inner_comm]

end Curvature.Green
