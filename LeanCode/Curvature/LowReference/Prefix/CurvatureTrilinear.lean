import Curvature.Coulomb.Data.CurvatureSource
import Curvature.LowReference.ConnectionClasses
import Curvature.LowReference.Prefix.CurvatureFaces
import Curvature.LowReference.Prefix.EllipticData
import Curvature.LowReference.Prefix.LeafBounds
import Curvature.NormalRecord.Fields
import Curvature.Strategy.Bel

/-!
# The Bel tensor and the balance on the product of a record

For `st:fd180-2:curvature`. The entries of the Bel tensor of a framed slab are the ones of the
product in the labels, and `k(e_i,e_j) = (A_i)_{0j}`. So the integral W of `|Q_{ij00}k^{ij}|` over
the spacetime is the integral over the product. The product of a normal record has the bounds
required for the regional balance.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

open Bel (ChartPoint)
open Connection (sign lower)
open DivCurl (arrayNorm)
open Optical.Lapse

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u

namespace Strategy.Slab

variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {z : ChartPoint}

/-- The Bel tensor in the frame, by the contraction formula. -/
theorem bel_entries (p : S.M) : Bel.entries (S.frame p) (S.Q p) =
    Bel.quadratic (fun a b c d => S.R (a,b,c,d) p)
      (WeylArray.leftDual fun a b c d => S.R (a,b,c,d) p) := by
  letI := tangent_finite A₄ p
  have hb : Observer.LorentzFrame (S.metric.flat p).toLinearMap (S.frame p) 0 := S.orthonormal p
  have hF : Bel.entries (S.frame p) (S.curvature p) = fun a b c d => S.R (a,b,c,d) p := by
    funext a b c d
    exact S.R_entries p a b c d
  have h := Bel.Q_frame (o := (S.frame p).orientation) hb (S.curvature p)
  rw [Bel.entries_leftDual hb rfl,hF] at h
  exact h

/-- The entries of the Bel tensor agree with the ones of the product. -/
theorem framed_bel (hz : z ∈ slab S.τ) :
    Bel.entries (S.frame (S.coords Ψ z)) (S.Q (S.coords Ψ z)) = (S.framed Ψ).belArray z := by
  have h : (fun a b c d => S.R (a,b,c,d) (S.coords Ψ z)) = (S.framed Ψ).frameCurvature z := by
    funext a b c d
    exact (S.framed_R Ψ hz (a,b,c,d)).symm
  rw [S.bel_entries,h]
  rfl

/-- The scalar `Q_{ij00}k^{ij}` in the labels. -/
theorem framed_trilinear (hz : z ∈ slab S.τ) :
    S.trilinear (S.coords Ψ z) = (S.framed Ψ).belSecond z := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.framed_bel Ψ hz,← S.framed_conn Ψ hz,(S.framed Ψ).kk_eq hz]
  refine congrArg (_ * ·) ?_
  change sign 0 * _ = _
  rw [show sign 0 = -1 from if_pos rfl,neg_one_mul]

/-- The scalar `Q_{ij00}k^{ij}` is continuous. -/
theorem trilinear_continuous : Continuous S.trilinear := by
  have hR (a) : Continuous (S.R a) := (Coulomb.four_smooth S.metric.toSmoothMetric
    S.setting.atlas (S.smooth _) (S.smooth _) (S.smooth _) (S.smooth _)).mdifferentiable.continuous
  have hA (a b c) : Continuous (S.conn a b c) := (S.conn_smooth a b c).mdifferentiable.continuous
  have hD (a) : Continuous (S.dualR a) := by
    refine Continuous.congr ?_ fun p => (S.dualR_apply a.1 a.2.1 a.2.2.1 a.2.2.2 p).symm
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => continuous_const.mul (hR (i,j,a.2.2.1,a.2.2.2)))
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ (hA _ _ _)
  refine Continuous.congr ?_ fun p => (S.Q_entries i.succ j.succ 0 0 p).symm
  exact (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun s _ =>
    (continuous_const.mul (hR _)).mul (hR _)).add (continuous_finsetSum _ fun l _ =>
      continuous_finsetSum _ fun s _ => (continuous_const.mul (hD _)).mul (hD _))

end Strategy.Slab

namespace NormalRecord.Record

open Initial.Annulus (Parameters)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The second form of the product is bounded. -/
theorem second_finite : ∃ K : ℝ, ∀ z ∈ slab N.S,
    arrayNorm (fun q : Fin 3 × Fin 3 => N.datum.framed.kk q.1 q.2 z) ≤ K := by
  have h (q : Fin 3 × Fin 3) : ∃ K : ℝ, ∀ z ∈ slab N.S, |N.datum.framed.kk q.1 q.2 z| ≤ K := by
    have H := N.jetData.second_entry q.1 q.2
    have hc : ∀ t ∈ Icc 0 N.S, Continuous fun x : Harmonic.X => N.datum.framed.kk q.1 q.2 (t,x) :=
      fun t ht => ((N.datum.framed.kk_smooth q.1 q.2).continuousOn).comp_continuous
        (Continuous.prodMk_right t) fun x => ⟨ht,mem_univ _⟩
    obtain ⟨K,-,hK⟩ := ((H.path 2).bounded (r := 0) hc).uniform N.length.1.le
    exact ⟨K,fun z hz => hK (Connection.Buffer.zero 0) z.1 hz.1 z.2⟩
  choose K hK using h
  refine ⟨√(∑ q, K q ^ 2),fun z hz => Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => ?_)⟩
  exact sq_le_sq' (neg_le_of_abs_le (hK q z hz)) (le_of_abs_le (hK q z hz))

/-- The product of a record has the data of the balance with `Λ = 2`. -/
theorem balance_data : ∃ K : ℝ, N.datum.framed.BalanceData 2 K := by
  obtain ⟨K,hK⟩ := N.second_finite
  exact ⟨K,N.normalData.vacuum,N.normalData.maximal,N.comparison_two,N.outputs.lapse,hK⟩

/-- The integral W over the spacetime is the integral over the product. -/
theorem trilinear_volume {K : ℝ} (D : N.datum.framed.BalanceData 2 K) :
    ∫⁻ y, ‖N.datum.R.S.trilinear y‖ₑ ∂N.datum.R.S.dM =
      ∫⁻ p in slab N.S, ‖N.datum.framed.belSecond p‖ₑ ∂D.toProduct.dV := by
  classical
  have hs : MeasurableSet (slab N.S) := measurableSet_Icc.prod .univ
  let B := N.datum.framed
  let f := (slab N.S).indicator fun p => ‖B.belSecond p‖ₑ
  have hc : ContinuousOn B.belSecond (slab N.S) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (B.belArray_smooth i.succ j.succ 0 0).continuousOn.mul (B.kk_smooth i j).continuousOn
  have hf : Measurable f := by
    rw [show f = (slab N.S).piecewise (fun p => ‖B.belSecond p‖ₑ) 0 from
      (piecewise_eq_indicator (s := slab N.S)).symm]
    exact hc.enorm.measurable_piecewise continuousOn_const hs
  rw [N.lintegral_volume (N.datum.R.S.trilinear_continuous.enorm.measurable),
    ← lintegral_indicator hs]
  refine Eq.trans ?_ (D.toProduct.lintegral_dV hf).symm
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  change _ = ∫⁻ x, f (t,x) * ENNReal.ofReal (B.n (t,x)) ∂Optical.PhaseSlab.sliceVolume B.product t
  rw [Strategy.Provisional.sliceVolume_leaf B ht]
  refine lintegral_congr fun x => congrArg (· * _) ?_
  have hz : ((t,x) : ChartPoint) ∈ slab N.S := ⟨ht,mem_univ _⟩
  exact (congrArg (‖·‖ₑ) (N.datum.R.S.framed_trilinear N.datum.R.label hz)).trans
    (indicator_of_mem hz fun p => ‖B.belSecond p‖ₑ).symm

end NormalRecord.Record
end Curvature
