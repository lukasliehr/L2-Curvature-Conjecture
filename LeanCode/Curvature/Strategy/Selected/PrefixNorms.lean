import Curvature.Strategy.Provisional.Ordinary.ScalarPremise
import Curvature.Strategy.Selected.PrefixMap

/-!
# Scalar norms of a prefix in the labels of the full slab

For `st:fd152-4:scalar`. The spacetime measure `n dt dμ_t` of the label product cut at the time r is
the volume of the restricted slab, and the slice norms agree. For a scalar the frame derivatives and
the array `(∑_j (A_j)_{αγ} e_jφ)_{α<γ}` in the labels are those of the restricted slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

open Bel (ChartPoint)
open Optical
open Optical.Lapse (Framed slab)

namespace Strategy.Provisional

variable {S : ℝ} (B : Framed S)

/-- The slice volume of the product is the leaf measure of the framed product. -/
theorem sliceVolume_leaf {t : ℝ} (ht : t ∈ Icc 0 S) :
    PhaseSlab.sliceVolume B.product t = B.leaf t :=
  (PhaseSlab.sliceVolume_eq B.product (EuclideanSpace.basisFun (Fin 3) ℝ) ht).trans
    (B.leaf_volume ht).symm

/-- The spacetime norm of a function continuous on the slab as an iterated integral. -/
theorem bulk_sq {f : ChartPoint → ℝ} (hf : ContinuousOn f (slab S)) :
    eLpNorm f 2 (PhaseSlab.slabVolume B.product) ^ 2 =
      ∫⁻ t in Icc 0 S, ∫⁻ x, ENNReal.ofReal (B.n (t,x)) * ‖f (t,x)‖ₑ ^ 2 ∂B.leaf t := by
  classical
  have hs : MeasurableSet (slab S) := measurableSet_Icc.prod .univ
  let h := (slab S).indicator f
  have hh : Measurable h := by
    rw [show h = (slab S).piecewise f 0 from (piecewise_eq_indicator (s := slab S) (f := f)).symm]
    exact hf.measurable_piecewise continuousOn_const hs
  have he : f =ᵐ[PhaseSlab.slabVolume B.product] h := by
    have hc : ∀ᵐ p ∂PhaseSlab.slabVolume B.product, p ∈ slab S :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_iff.mpr (PhaseSlab.flatVolume_compl B.product))
    filter_upwards [hc] with p hp
    exact (indicator_of_mem hp f).symm
  have h₂ : eLpNorm h 2 (PhaseSlab.slabVolume B.product) ^ 2 =
      ∫⁻ p, ‖h p‖ₑ ^ 2 ∂PhaseSlab.slabVolume B.product := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := h) (μ := PhaseSlab.slabVolume B.product)
      (p := 2) (by norm_num)
    simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] using h
  rw [eLpNorm_congr_ae he,h₂,PhaseSlab.lintegral_slabVolume _ (hh.enorm.pow_const 2)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [sliceVolume_leaf B ht]
  refine lintegral_congr fun x => ?_
  exact congrArg (fun a => ENNReal.ofReal (B.n (t,x)) * ‖a‖ₑ ^ 2)
    (indicator_of_mem (show (t,x) ∈ slab S from ⟨ht,mem_univ _⟩) f)

end Strategy.Provisional

namespace Strategy.Slab

open DivCurl (arrayNorm)
open Provisional (slab_subset bulk_sq)

local notation "A₄" => 𝓡∂ 4
local notation "E₃" => Harmonic.X
local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u
variable (S : Slab.{u}) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- Integrals over the initial leaf along the flow as integrals over the labels. -/
theorem flow_integral (F : S.M → ℝ≥0∞) (u : S.J) :
    ∫⁻ z, F (S.X (u,z)) ∂S.μ S.zero = ∫⁻ x, F (S.coords Ψ (u,x)) ∂(S.framed Ψ).leaf u :=
  ((S.flow_volume u).lintegral_comp_emb (S.flow u).toHomeomorph.measurableEmbedding
    fun y => F (S.j u y)).trans
      ((S.framed_leaf Ψ u).lintegral_comp_emb (S.labels Ψ u).toHomeomorph.measurableEmbedding
        fun y => F (S.j u y)).symm

variable {r : ℝ} (hr : r ∈ Ioc 0 S.τ)

/-- The spacetime norms of the cut label product and of the restricted slab agree. -/
theorem prefix_bulk {F : (S.initial hr).M → ℝ} (hF : Measurable F) {f : ChartPoint → ℝ}
    (hf : ContinuousOn f (slab r)) (h : ∀ z ∈ slab r, f z = F (S.prefixMap Ψ hr z)) :
    eLpNorm f 2 (PhaseSlab.slabVolume (Provisional.cut (S.framed Ψ) hr).product) =
      eLpNorm F 2 (S.initial hr).dM := by
  let S' := S.initial hr
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [bulk_sq _ hf,← S'.total_last,S'.total_sq hF le_rfl]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hG := S'.flow_integral (S.restrictLabels Ψ hr.1 hr.2)
    (fun p => ‖F p‖ₑ ^ 2 * ENNReal.ofReal (S'.n p)) ⟨t,ht⟩
  refine Eq.trans ?_ hG.symm
  rw [S.prefixMap_leaf Ψ hr ht]
  refine lintegral_congr fun x => ?_
  have hz : (t,x) ∈ slab r := ⟨ht,mem_univ _⟩
  rw [h _ hz,mul_comm]
  exact congrArg (fun a => ‖F (S.prefixMap Ψ hr (t,x))‖ₑ ^ 2 * ENNReal.ofReal a)
    (S.prefixMap_lapse Ψ hr hz)

/-- The slice norms agree. -/
theorem prefix_slice (F : (S.initial hr).M → ℝ) {f : ChartPoint → ℝ}
    (h : ∀ z ∈ slab r, f z = F (S.prefixMap Ψ hr z)) (q : ℝ≥0∞) {t : ℝ} (ht : t ∈ Icc 0 r) :
    eLpNorm (fun x => f (t,x)) q ((Provisional.cut (S.framed Ψ) hr).leaf t) =
      (S.initial hr).slice q F t := by
  rw [S.prefixMap_leaf Ψ hr ht]
  refine Eq.trans (congrArg (fun k => eLpNorm k q _) (funext fun x => ?_))
    ((S.initial hr).framed_slice (S.restrictLabels Ψ hr.1 hr.2) q F ⟨t,ht⟩)
  exact h _ ⟨ht,mem_univ _⟩

section Scalars

variable {ψ : (S.initial hr).M → ℝ} (hψ : SmoothScalar A₄ ψ) {φ : ChartPoint → ℝ}
    (h : ∀ z ∈ slab r, φ z = ψ (S.prefixMap Ψ hr z)) {z : ChartPoint} (hz : z ∈ slab r)
include hψ h hz

/-- The length of the spatial frame derivatives of a scalar. -/
theorem prefix_gradient : Lapse.Framed.len ((Provisional.cut (S.framed Ψ) hr).ds φ) z =
    (S.initial hr).len ((S.initial hr).grad fun _ : Unit => ψ) (S.prefixMap Ψ hr z) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (· ^ 2) (S.prefixMap_D Ψ hr hz hψ h j.succ)

/-- The length of the array `(∑_j (A_j)_{αγ} e_jφ)_{α<γ}`. -/
theorem prefix_transport {d : ℝ} (G : Provisional.Geometry r d)
    (hG : G.toFramed = Provisional.cut (S.framed Ψ) hr) :
    Lapse.Framed.len (G.transportArray φ) z =
      (S.initial hr).len ((S.initial hr).transportScalar ψ) (S.prefixMap Ψ hr z) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  have hs : G.transportArray φ a z =
      (S.initial hr).transportScalar ψ (a,default) (S.prefixMap Ψ hr z) := by
    change ∑ j : Fin 3, G.pairs (j,a) z * G.ds φ j z =
      ∑ j : Fin 3, (S.initial hr).A (j,a) (S.prefixMap Ψ hr z) *
        (S.initial hr).d j.succ ψ (S.prefixMap Ψ hr z)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG]
    exact congrArg₂ (· * ·) (S.prefixMap_conn Ψ hr hz _ _ _)
      (S.prefixMap_D Ψ hr hz hψ h j.succ)
  exact congrArg (· ^ 2) hs

end Scalars
end Strategy.Slab
end Curvature
