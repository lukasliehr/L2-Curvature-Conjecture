import Curvature.Weighted.Elliptic.Low

/-!
# Weighted decay at the central index

For `st:weighted-elliptic-b:central-embedding`, use the whole-space
decay of the continuously represented end piece. On the plateau
it is exactly the original scalar in these coordinates.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace CoreAtlas
variable (A : CoreAtlas M) {u v : M → ℝ} {δ : ℝ}

theorem scalarPiece_continuous (hv : Continuous v) (q : A.Index) :
    Continuous (A.scalarPiece v q) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ (A.chart q).target
  · have hc := (A.chart q).continuousAt_symm hx
    apply (((A.smooth q).continuous.continuousAt.comp hc).mul
      (hv.continuousAt.comp hc)).congr_of_eventuallyEq
    exact ((A.chart q).open_target.eventually_mem hx).mono fun _ hy => A.scalarPiece_on q v hy
  · have hn : x ∉ (A.chart q '' tsupport (A.ζ q)) := fun h => hx (A.image_target q h)
    apply continuousAt_const.congr_of_eventuallyEq
    exact ((A.closed_image q).isOpen_compl.eventually_mem hn).mono fun _ hy => A.piece_off q _ hy

def heightCost (δ : ℝ) (hd : δ ≤ 0) : ℝ≥0∞ :=
  (A.height_sum hd).choose * (pointConstant δ * pieceCost)

theorem heightCost_finite (δ : ℝ) (hd : δ ≤ 0) : A.heightCost δ hd < ⊤ :=
  ENNReal.mul_lt_top (A.height_sum hd).choose_spec.1
    (ENNReal.mul_lt_top (pointConstant_lt_top _) pieceCost_finite)

def weightedTail (δ : ℝ) (v : M → ℝ) (i : Fin A.ne) (R : ℝ) :=
  ⨆ p ∈ Green.endTail (A.ends i) R, ENNReal.ofReal (A.w p ^ (-δ)) * ‖v p‖ₑ

variable [MeasurableSpace M] [BorelSpace M]

theorem height_bound (hd : δ ∈ Ico (-1/2:ℝ) 0) (hu : A.MemScalar 2 δ u)
    (hv : Continuous v) (he : v =ᵐ[Harmonic.volumeMeasure hg] u) :
    A.height δ v ≤ A.heightCost δ hd.2.le * A.scalarNorm 2 δ u := by
  have hh (q : A.Index) := A.scalarPiece_congr q he
  rw [heightCost,mul_assoc]
  have hb (q : A.Index) (x : X) :
      ENNReal.ofReal (weight x ^ (-δ)) * ‖A.scalarPiece v q x‖ₑ ≤
        pointConstant δ * pieceCost * A.scalarNorm 2 δ u := by
    have hm := A.piece_weighted hd.1 hu q
    have hi := hm.congr (ae_restrict_of_ae (hh q).symm)
    have h := hi.pointwise_bound (A.scalarPiece_continuous hv q) x
    rw [← ofReal_norm,powWeight_norm,ENNReal.ofReal_mul (Real.rpow_pos_of_pos
      (weight_pos _) _).le,ofReal_norm,← hm.1.norm_congr (ae_restrict_of_ae (hh q).symm)] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_right (A.piece_bound hd.1 hu.1 q) _)
  have ht := (A.height_sum hd.2.le).choose_spec.2 (A.scalarPiece_continuous hv) hh hb
  rwa [A.assemble_scalarPiece] at ht

theorem weighted_decay (hd : -1/2 ≤ δ) (hu : A.MemScalar 2 δ u)
    (hv : Continuous v) (he : v =ᵐ[Harmonic.volumeMeasure hg] u) (i : Fin A.ne) :
    Tendsto (A.weightedTail δ v i) atTop (𝓝 0) := by
  have h := (A.piece_weighted hd hu (.inl i)).congr
    (ae_restrict_of_ae (A.scalarPiece_congr (.inl i) he).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.pointwise_decay (A.scalarPiece_continuous hv _)) (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (2*A.R₀)] with R hR
  refine iSup_le fun p => iSup_le fun hp =>
    le_iSup_of_le (A.ends i p) (le_iSup_of_le (show R ≤ ‖A.ends i p‖ from
      (show R < ‖A.ends i p‖ from hp.2).le) ?_)
  have hr : 2*A.R₀ < ‖A.ends i p‖ := hR.trans_lt hp.2
  have hw := A.w_end i _ hr.le
  rw [(A.ends i).left_inv hp.1] at hw
  have hz : A.scalarPiece v (.inl i) (A.ends i p) = v p := by
    have ht : A.ends i p ∈ (A.chart (.inl i)).target := (A.ends i).map_source hp.1
    rw [A.scalarPiece_on _ _ ht]
    change A.ζ (.inl i) ((A.ends i).symm (A.ends i p)) *
      v ((A.ends i).symm (A.ends i p)) = v p
    rw [(A.ends i).left_inv hp.1,A.plateau i p ⟨hp.1,hr⟩,one_mul]
  rw [hw,← ofReal_norm,← ofReal_norm,powWeight_norm,hz,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos (weight_pos _) _).le]

end CoreAtlas
end Curvature.Weighted.Elliptic
