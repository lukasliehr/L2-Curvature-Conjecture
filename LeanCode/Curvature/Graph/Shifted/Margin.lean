import Curvature.Weighted.Elliptic.UniformLapse
import Curvature.Weighted.Elliptic.Weaker

/-!
# Identifying the normalized lapse at a weaker weight

For Lemma 28.18, both inclusions keep the given representative.
Use injectivity of the shifted operator to identify the two
preimages of the potential, then use full support of metric volume
to identify their continuous versions at every point.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V : M → ℝ} {δ : ℝ} (hd : -1/2 ≤ δ)
    (T : A.XSpace (-1/2) ≃L[ℝ] A.CentralSpace)
    (L : A.XSpace δ ≃L[ℝ] A.Y δ)
    (hT : ∀ x, A.centralRepr (T x) =ᵐ[A.μ] operator hg V (A.reprX x))
    (hL : ∀ x, A.yRepr δ (L x) =ᵐ[A.μ] operator hg V (A.reprX x))

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

include hT hL

theorem shift_commutes (hV : A.Potential V) (x : A.XSpace (-1/2)) :
    L (A.inclusionX hg hd x) = A.inclusionY hd (T x) := by
  apply A.y_ext δ
  refine (hL _).trans ((operator_congr hg (A.source_local hV.weighted).1
    (A.memX_repr _).1.1 EventuallyEq.rfl (A.inclusionX_repr hg hd x)).trans ?_)
  exact ((A.inclusionY_repr hd _).trans (hT x)).symm

theorem shift_inverse (hV : A.Potential V) (y : A.CentralSpace) :
    L.symm (A.inclusionY hd y) = A.inclusionX hg hd (T.symm y) := by
  exact L.symm_apply_eq.mpr ((congrArg (A.inclusionY hd) (T.apply_symm_apply y)).symm.trans
    (A.shift_commutes hd T L hT hL hV (T.symm y)).symm)

include hd in
theorem shift_lapse (hV : A.Potential V) {c : ℝ} {y : A.CentralSpace} {n : M → ℝ}
    (hy : A.centralRepr y =ᵐ[A.μ] V) (hn : ContMDiff I 𝓘(ℝ,ℝ) ∞ n)
    (he : (fun p => 1-n p) =ᵐ[A.μ] A.reprX (T.symm y)) (hc : ∀ p, c ≤ n p) :
    ∃ z : A.Y δ, A.yRepr δ z =ᵐ[A.μ] V ∧
      ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[A.μ] A.reprX (L.symm z) ∧ ∀ p, c ≤ 1 - v p := by
  let z := A.inclusionY hd y
  have hh : (fun p => 1-n p) =ᵐ[A.μ] A.reprX (L.symm z) := by
    rw [show L.symm z = _ from A.shift_inverse hd T L hT hL hV y]
    exact he.trans (A.inclusionX_repr hg hd _).symm
  have hv : Continuous (fun p => 1 - n p) := continuous_const.sub hn.continuous
  refine ⟨z,(A.inclusionY_repr hd y).trans hy,_,⟨hv,hh,fun p => ?_⟩,fun v hv' => ?_⟩
  · rw [sub_sub_cancel]
    exact hc p
  · exact CoreAtlas.continuous_unique hv'.1 hv (hv'.2.1.trans hh.symm)

end AtlasData
end Curvature.Weighted.Elliptic
