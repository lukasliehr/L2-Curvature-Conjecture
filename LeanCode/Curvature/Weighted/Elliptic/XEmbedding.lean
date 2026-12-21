import Curvature.Weighted.Elliptic.XSpace

/-! # Inclusion into the weaker Jacobi domain for `st:a3-jacobi:weaker`. -/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
set_option synthInstance.maxHeartbeats 300000
namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {δ γ : ℝ} {f : M → ℝ}
variable [MeasurableSpace M] [BorelSpace M]
variable (hg : IsRiemannian I g) (h : δ ≤ γ)

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def includeX (hg : IsRiemannian I g) (h : δ ≤ γ) : A.XSpace δ →ₗ[ℝ] A.XSpace γ where
  toFun u := ((A.exists_reprX hg).mp (A.memX_mono h (A.memX_repr u))).choose
  map_add' u v := by
    have ht (x : A.XSpace δ) := ((A.exists_reprX hg).mp (A.memX_mono h (A.memX_repr x))).choose_spec
    refine A.xSpace_ext ((ht _).trans ((A.reprX_add hg u v).trans ?_))
    exact ((ht u).add (ht v)).symm.trans (A.reprX_add hg _ _).symm
  map_smul' t u := by
    have ht (x : A.XSpace δ) := ((A.exists_reprX hg).mp (A.memX_mono h (A.memX_repr x))).choose_spec
    refine A.xSpace_ext ((ht _).trans ((A.reprX_smul hg t u).trans ?_))
    exact ((ht u).const_smul t).symm.trans (A.reprX_smul hg t _).symm

theorem includeX_repr (u : A.XSpace δ) :
    A.reprX (A.includeX hg h u) =ᵐ[Harmonic.volumeMeasure hg] A.reprX u :=
  ((A.exists_reprX hg).mp (A.memX_mono h (A.memX_repr u))).choose_spec

theorem includeX_bound (u : A.XSpace δ) : ‖A.includeX hg h u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul,← enorm_le_iff_norm_le,A.xNorm_eq_of_ae hg _ (A.includeX_repr hg h u),A.xNorm_eq u]
  exact A.xNorm_mono h _

/-- The inclusion takes the same a.e. class at the weaker weight. -/
def inclusionX (hg : IsRiemannian I g) (h : δ ≤ γ) : A.XSpace δ →L[ℝ] A.XSpace γ :=
  (A.includeX hg h).mkContinuous 1 (A.includeX_bound hg h)

theorem inclusionX_repr (u : A.XSpace δ) :
    A.reprX (A.inclusionX hg h u) =ᵐ[Harmonic.volumeMeasure hg] A.reprX u :=
  A.includeX_repr hg h u

theorem inclusionX_injective : Function.Injective (A.inclusionX hg h) := by
  intro u v he
  apply A.xSpace_ext (hg := hg)
  exact (A.inclusionX_repr hg h u).symm.trans
    ((congrArg (A.reprX (δ := γ)) he).eventuallyEq.trans (A.inclusionX_repr hg h v))

end CoreAtlas
end Curvature.Weighted.Elliptic
