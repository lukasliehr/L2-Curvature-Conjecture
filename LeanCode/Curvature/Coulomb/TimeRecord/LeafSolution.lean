import Curvature.LowReference.JetData
import Curvature.Recovery.Setting.Potential
import Curvature.Strategy.Restrict.Inverse
import Curvature.LeafInverse.Sobolev
import Curvature.Strategy.NormalGraph.CollarArrays

/-!
# The weak equation of a leaf in global labels

For `st:fd198-1:time-record`. A global chart `e : ℝ³ → N` of a Riemannian leaf is an isometry for
the metric in the labels. Compactly supported smooth tests correspond in both directions, the
components of a weak differential are the weak partial derivatives and the pairing is
`g^{pq} ξ_p η_q`. If the metric is comparable to the Cartesian metric, then the classes `L⁶` and
`L²` agree. Hence the weak inverse on N is the solution of the weak equation in the labels.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open LeafInverse (coords coords_differential coords_measurable coords_mem coords_norms coords_weak
  length_measurable mem_chart_iff pair_coords test_comp)
open LowReference (LeafPoisson inversePairing)
open MetricWeights (Comparable)
open Optical.Lapse (Framed)
open Sobolev (classicalGradient)
open Strategy (IsInverse pairing)
open Strategy.NormalGraph (metricArray metricArray_matrix)

local notation "S₃" => 𝓘(ℝ,X)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {h : BilinearField 𝓘(ℝ,X) N}
  (hh : IsRiemannian 𝓘(ℝ,X) h) (e : X ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ N) {a t Λ : ℝ} {B : Framed a}
  {f u : N → ℝ}

section Transport

variable (ht : t ∈ Icc 0 a) (he : inducedField S₃ S₃ e h = B.leafMetric t)
include ht he

omit [T2Space N] in
theorem label_integral (F : N → ℝ) :
    ∫ y, F y ∂volumeMeasure hh = ∫ x, F (e x) ∂B.leaf t := by
  rw [B.leaf_volume ht]
  exact ((Green.pull_volume e (B.leaf_riemannian ht) hh he).integral_comp
    e.toHomeomorph.measurableEmbedding F).symm

omit [IsManifold 𝓘(ℝ,X) ∞ N] [T2Space N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] ht in
theorem label_metric : GlobalChart.metric h e.symm = B.leafMetric t := he

omit [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] ht in
theorem label_pairing (hh : IsRiemannian 𝓘(ℝ,X) h) (q b : Green.Covector N) (x : X) :
    Green.pair h q b (e x) = inversePairing B t x (coords e.symm q x) (coords e.symm b x) := by
  refine (pair_coords e.symm hh q b x).trans ?_
  rw [label_metric e he,← metricArray_matrix]
  simp only [inversePairing,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

end Transport

variable (hΛ : 1 ≤ Λ) (hc : Comparable (B.leafMetric t) Λ) (ht : t ∈ Icc 0 a)
  (he : inducedField S₃ S₃ e h = B.leafMetric t)
include hΛ hc ht he

omit [T2Space N] in
/-- A weak solution on the leaf solves the weak equation in the labels. -/
theorem leafPoisson_of_weak (hu : Strategy.WeakPoisson hh (pairing hh f) u) :
    LeafPoisson B t (fun x => f (e x)) fun x => u (e x) := by
  have hc' : Comparable (GlobalChart.metric h e.symm) Λ := (label_metric e he).symm ▸ hc
  obtain ⟨h₆,q,hq,hm,hw⟩ := hu
  refine ⟨(mem_chart_iff e.symm hΛ hc' (by norm_num)).mp h₆,coords e.symm q,coords_weak e.symm hq,
    coords_mem e.symm hh hΛ hc' one_le_two (coords_measurable e.symm hq.differential) hm,
      fun φ hφ hk => ?_⟩
  have h₁ := hw _ (test_comp e.symm hφ hk)
  rw [pairing,label_integral hh e ht he,label_integral hh e ht he] at h₁
  have hd : coords e.symm (mvfderiv S₃ (φ ∘ e.symm)) = classicalGradient φ := by
    rw [coords_differential e.symm (hφ.contMDiff.comp e.symm.contMDiff)]
    exact congrArg Elliptic.Flat.grad (funext fun x => congrArg φ (e.symm_apply_apply x))
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h₁.trans
    (integral_congr_ae (.of_forall fun x => ?_)))
  · dsimp only
    rw [label_pairing e he hh,hd]
  · exact congrArg (f (e x) * ·) (congrArg φ (e.symm_apply_apply x))

/-- A smooth function which solves the equation in the labels is a weak solution on the leaf. -/
theorem weak_of_leafPoisson (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u)
    (hp : LeafPoisson B t (fun x => f (e x)) fun x => u (e x)) :
    Strategy.WeakPoisson hh (pairing hh f) u := by
  have hc' : Comparable (GlobalChart.metric h e.symm) Λ := (label_metric e he).symm ▸ hc
  obtain ⟨h₆,G,hG,hm,hw⟩ := hp
  have hs : ContDiff ℝ ∞ fun x => u (e x) := contMDiff_iff_contDiff.mp (hu.comp e.contMDiff)
  have hd : coords e.symm (mvfderiv S₃ u) = classicalGradient fun x => u (e x) :=
    coords_differential e.symm hu
  have ha : G =ᵐ[volume] classicalGradient fun x => u (e x) := by
    have := hG.unique (LowReference.classical_gradient (hs.of_le (by simp)))
    rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at this
  have hm' : MemLp (coords e.symm (mvfderiv S₃ u)) 2 volume := hd ▸ hm.ae_eq ha
  refine (Recovery.weakPoisson_iff hh hu).mpr ⟨(mem_chart_iff e.symm hΛ hc' (by norm_num)).mpr h₆,
    ⟨length_measurable e.symm hh hΛ hc' hm'.1,
      (coords_norms e.symm hh hΛ hc' _ one_le_two).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.2)⟩,fun φ hφ hk => ?_⟩
  have hφ' : ContDiff ℝ ∞ fun x => φ (e x) := contMDiff_iff_contDiff.mp (hφ.comp e.contMDiff)
  have hk' : HasCompactSupport fun x => φ (e x) := hk.comp_homeomorph e.toHomeomorph
  rw [label_integral hh e ht he,label_integral hh e ht he]
  refine Eq.trans ?_ (hw _ hφ' hk')
  rw [B.leaf_volume ht]
  have hv : G =ᵐ[volumeMeasure (B.leaf_riemannian ht)] classicalGradient fun x => u (e x) := by
    rw [← B.leaf_volume ht]
    exact (withDensity_absolutelyContinuous _ _).ae_eq ha
  refine integral_congr_ae (hv.mono fun x hx => ?_)
  dsimp only
  rw [label_pairing e he hh,hd,hx]
  exact congrArg _ (congrFun (coords_differential e.symm hφ) x)

/-- The slice inverse from existence and uniqueness in the labels. -/
theorem inverse_of_labels (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u)
    (hp : LeafPoisson B t (fun x => f (e x)) fun x => u (e x))
    (hq : ∀ w, LeafPoisson B t (fun x => f (e x)) w → w =ᵐ[volume] fun x => u (e x)) :
    IsInverse hh (pairing hh f) u where
  solution := weak_of_leafPoisson hh e hΛ hc ht he hu hp
  unique w hw := by
    have hc' : Comparable (GlobalChart.metric h e.symm) Λ := (label_metric e he).symm ▸ hc
    exact (LeafInverse.ae_iff e.symm hh hΛ hc').mpr
      (hq _ (leafPoisson_of_weak hh e hΛ hc ht he hw))

end Curvature.Coulomb.TimeRecord
