import Curvature.Weighted.Elliptic.Low.Pieces

/-!
# Continuous partition representatives and uniform decay

For `st:fm016-3:low-derivatives`, the closed supports ensure that
the continuous pieces remain continuous at the boundary of each chart.
The weight estimate is uniform over the finitely many ends.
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
variable (A : CoreAtlas M) {u : M → ℝ} {z : X → ℝ} {δ : ℝ}

def pull (q : A.Index) (z : X → ℝ) : M → ℝ :=
  (A.chart q).source.indicator (z ∘ A.chart q)

theorem pull_support (q : A.Index) (hz : Continuous z)
    (he : z =ᵐ[volume] A.scalarPiece u q) : tsupport (A.pull q z) ⊆ tsupport (A.ζ q) := by
  let V := (A.chart q '' tsupport (A.ζ q))ᶜ
  have ho : IsOpen V := (A.closed_image q).isOpen_compl
  have hv : z =ᵐ[volume.restrict V] 0 := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ho.measurableSet] with x hx hx'
    exact hx.trans (A.piece_off q _ hx')
  have h₀ : EqOn z 0 V := Measure.eqOn_of_ae_eq hv hz.continuousOn
    continuousOn_const (by rw [ho.interior_eq]; exact subset_closure)
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  apply hp
  by_cases hm : p ∈ (A.chart q).source
  · rw [pull,indicator_of_mem hm,Function.comp_apply]
    apply h₀
    rintro ⟨p',hp',he'⟩
    exact hn (((A.chart q).injOn (A.support_source q hp') hm he') ▸ hp')
  · exact indicator_of_notMem hm _

theorem pull_continuous (q : A.Index) (hz : Continuous z)
    (he : z =ᵐ[volume] A.scalarPiece u q) : Continuous (A.pull q z) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p ∈ (A.chart q).source
  · apply (hz.continuousAt.comp ((A.chart q).continuousAt hp)).congr_of_eventuallyEq
    exact ((A.chart q).open_source.eventually_mem hp).mono fun _ hy => indicator_of_mem hy _
  · have hn := notMem_tsupport_iff_eventuallyEq.mp (show p ∉ tsupport (A.pull q z) from
      fun hm => hp (A.support_source q (A.pull_support q hz he hm)))
    exact continuousAt_const.congr_of_eventuallyEq hn

theorem pull_smooth (q : A.Index) (hz : ContDiff ℝ 1 z)
    (he : z =ᵐ[volume] A.scalarPiece u q) : ContMDiff I 𝓘(ℝ,ℝ) 1 (A.pull q z) := by
  intro p
  by_cases hp : p ∈ (A.chart q).source
  · have hs : ContMDiff I 𝓘(ℝ,ℝ) 1 z := contMDiff_iff_contDiff.mpr hz
    apply ((hs _).comp p ((contMDiffAt_of_mem_maximalAtlas (A.atlas q) hp).of_le
      (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω)))).congr_of_eventuallyEq
    exact ((A.chart q).open_source.eventually_mem hp).mono fun _ hy => indicator_of_mem hy _
  · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (fun hm => hp (A.support_source q (A.pull_support q hz.continuous he hm))))

def Vanishes (u : M → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2*A.R₀ ≤ R ∧
    ∀ i, ∀ p ∈ Green.endTail (A.ends i) R, ‖u p‖ < ε

def height (δ : ℝ) (u : M → ℝ) := ⨆ p, ENNReal.ofReal (A.w p ^ (-δ)) * ‖u p‖ₑ

theorem decay (hd : δ < 0) (h : A.height δ u < ⊤) : A.Vanishes u := by
  let C := (A.height δ u).toReal
  have ht : Tendsto (fun r : ℝ => r ^ δ * C) atTop (𝓝 0) := by
    simpa only [neg_neg,zero_mul] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hd)).mul_const C
  intro ε hε
  obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop (2*A.R₀)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨R,hR,fun i p hp => ?_⟩
  have hp' : R < ‖A.ends i p‖ := hp.2
  have hw := A.w_end i _ (hR.trans hp'.le)
  rw [(A.ends i).left_inv hp.1] at hw
  have hr : R ≤ A.w p := by
    rw [hw,weight]
    exact hp'.le.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
  have hb : (A.w p ^ (-δ)) * ‖u p‖ ≤ C := by
    have hu : ENNReal.ofReal (A.w p ^ (-δ)) * ‖u p‖ₑ ≤ A.height δ u :=
      le_iSup (fun x => ENNReal.ofReal (A.w x ^ (-δ)) * ‖u x‖ₑ) p
    rw [← ofReal_norm,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (A.w_pos p) _).le] at hu
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hu
  rw [Real.rpow_neg (A.w_pos p).le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos (A.w_pos p) _)] at hb
  exact lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by linarith [A.radius]) hr hd.le)
    ENNReal.toReal_nonneg)) he

end CoreAtlas
end Curvature.Weighted.Elliptic
