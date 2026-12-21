import Curvature.Graph.Shifted.Hilbert.Perturbation
import Curvature.Weighted.Elliptic.Conjugation

/-!
# Transport of the Hilbert inverse to the shifted classes

Use the norm of the positive-weight map on the domain and that
of the negative-weight map on the source. These two costs are
defined on the common atlas, before a metric is chosen.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem transport_inverse {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (U : E ≃L[ℝ] E') (V : F ≃L[ℝ] F') (B : E ≃L[ℝ] F)
    {K : ℝ} (hk : 0 ≤ K) (hB : ∀ y, ‖B.symm y‖ ≤ 2*K * ‖y‖)
    {D C : ℝ≥0∞} (hd : ‖U.toContinuousLinearMap‖ₑ ≤ D) (hD : D < ⊤)
    (hc : ‖V.symm.toContinuousLinearMap‖ₑ ≤ C) (hC : C < ⊤) (y : F') :
    ‖((U.symm.trans B).trans V).symm y‖ ≤ max 1 (D.toReal * (2*K * C.toReal)) * ‖y‖ := by
  have hd' : ‖U.toContinuousLinearMap‖ ≤ D.toReal := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono hD.ne hd
  have hc' : ‖V.symm.toContinuousLinearMap‖ ≤ C.toReal := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono hC.ne hc
  change ‖U (B.symm (V.symm y))‖ ≤ _
  refine (U.toContinuousLinearMap.le_of_opNorm_le hd' _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  rw [mul_assoc, mul_assoc (2*K)]
  exact mul_le_mul_of_nonneg_left ((hB _).trans
    (mul_le_mul_of_nonneg_left (V.symm.toContinuousLinearMap.le_of_opNorm_le hc' y)
      (by positivity))) ENNReal.toReal_nonneg

namespace CoreAtlas
variable (A : CoreAtlas M) (K W : ℝ)

def shiftCost := max 1 ((A.profileCost (Profile.exponential (shiftEpsilon K W)) 2).toReal *
  (2*K * (A.profileCost (Profile.exponential (-shiftEpsilon K W)) 0).toReal))

theorem shiftCost_one : 1 ≤ A.shiftCost K W := le_max_left _ _

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {V : M → ℝ}
    (hV : A.Potential V) {K W : ℝ}

theorem shift_transport (hK : 1 ≤ K)
    (B : A.Space 2 (-1/2) ≃L[ℝ] A.Space 0 (-5/2))
    (hB : ∀ x, B x = A.conjugated hV (shiftEpsilon K W) x)
    (hn : ∀ y, ‖B.symm y‖ ≤ 2*K * ‖y‖) :
    ∃ L : A.Space 2 (shiftEpsilon K W - 1/2) ≃L[ℝ] A.Space 0 (shiftEpsilon K W - 5/2),
      (∀ x, A.repr (L x) =ᵐ[A.μ] operator hg V (A.repr x)) ∧
        ∀ y, ‖L.symm y‖ ≤ A.shiftCost K W * ‖y‖ := by
  let p := shiftEpsilon K W
  let U := A.domainPower p
  let T := A.sourcePower p
  have hd := (A.weightIso_bounds hg (le_refl 2) (by ring : p-1/2 = -1/2+p)).1
  have hc := (A.weightIso_bounds hg (by decide : 0 ≤ 2) (by ring : p-5/2 = -5/2+p)).2
  refine ⟨(U.symm.trans B).trans T,fun x => ?_,
    transport_inverse U T B (zero_le_one.trans hK) hn hd (A.toCoreAtlas.profileCost_finite (Profile.exponential p) 2)
      hc (A.toCoreAtlas.profileCost_finite (Profile.exponential (-p)) 0)⟩
  have he : T (B (U.symm x)) = A.shiftedJ hV p x := by
    rw [hB]
    rfl
  change A.repr (T (B (U.symm x))) =ᵐ[A.μ] _
  rw [he]
  exact A.shiftedJ_repr hV p x

end AtlasData
end Curvature.Weighted.Elliptic
