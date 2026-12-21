import Curvature.Geometry.IsometricPullbacks.Regularity
import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Introduction.Size

/-!
# Invariance of all intrinsic orders

For `st:fm208-1:isometric-pullbacks`, the extended L² sizes agree
without any integrability assumption. The second form and the Ricci
tensor are transported by the same metric diffeomorphism.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold I ∞ M] [IsManifold I ∞ N]
    (e : Diffeomorph I I M N ∞)
    {g k : BilinearField I M} {g' k' : BilinearField I N}
    (hg : IsRiemannian I g) (hg' : IsRiemannian I g')
    (he : inducedField I I e g' = g)
    {q : ℕ} {A : Tensor.Field X M 0 q} {B : Tensor.Field X N 0 q}

include he

theorem covJets (hA : Coarea.RegularTensor I Initial.basis ∞ A)
    (hB : Coarea.RegularTensor I Initial.basis ∞ B) (hAB : A = pull e B) (j : ℕ) :
    hg.covJets hA j = pull e (hg'.covJets hB j) := by
  subst A
  exact jets e hg hg' he Initial.basis (regular_of_coarea _ hB) j

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem tensorL2 (B : Tensor.Field X N 0 q) :
    hg.tensorL2 (pull e B) = hg'.tensorL2 B := by
  have hr : Set.range e = Set.univ := (show Function.Surjective e from e.surjective).range_eq
  simpa only [Measure.restrict_univ,image_univ,hr,IsRiemannian.tensorL2,Harmonic.volumeMeasure] using
    tensor_eLpNorm e hg hg' he (EuclideanSpace.basisFun (Fin 3) ℝ) univ B 2

theorem ricci_size (j : ℕ) :
    hg.tensorL2 (hg.ricciJetTensor j) = hg'.tensorL2 (hg'.ricciJetTensor j) := by
  rw [ricciJetTensor e hg hg' he,tensorL2 e hg hg' he]

theorem covariant_size (hA : Coarea.RegularTensor I Initial.basis ∞ A)
    (hB : Coarea.RegularTensor I Initial.basis ∞ B) (hAB : A = pull e B) (j : ℕ) :
    hg.tensorL2 (hg.covJets hA j) = hg'.tensorL2 (hg'.covJets hB j) := by
  rw [covJets e hg hg' he hA hB hAB,tensorL2 e hg hg' he]

variable (hk : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField k))
    (hk' : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField k'))
    (hkEq : inducedField I I e k' = k)
include hkEq

theorem intrinsicTerm (j : ℕ) : hg.intrinsicTerm hk j = hg'.intrinsicTerm hk' j := by
  rw [IsRiemannian.intrinsicTerm,IsRiemannian.intrinsicTerm,ricci_size e hg hg' he,
    covariant_size e hg hg' he hk hk' (form e hkEq)]

theorem intrinsicSize (m : ℕ) : hg.intrinsicSize hk m = hg'.intrinsicSize hk' m :=
  Finset.sum_congr rfl fun j _ => intrinsicTerm e hg hg' he hk hk' hkEq j

omit he hkEq in
theorem initial_size (L L' : MaximalData) (Φ : Diffeomorph I I L.M L'.M ∞)
    (hΦ : inducedField I I Φ L'.g = L.g) (hkΦ : inducedField I I Φ L'.k = L.k) (m : ℕ) :
    L.P m = L'.P m :=
  intrinsicSize Φ L.metric L'.metric hΦ L.k_regular.coarea L'.k_regular.coarea hkΦ m

end Curvature.IsometricPullback
