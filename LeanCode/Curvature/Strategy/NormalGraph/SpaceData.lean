import Curvature.Extension.Reference
import Curvature.Initial.Physical

/-!
# Signed normalization of maximal vacuum initial data

Lemma `st:fd039-1:normalized-initial`. Smooth symmetric forms on `ℝ³` are fields of symmetric
matrices. When the metric lies between `I/2` and `3I/2`, it is complete, and the pair is maximal
vacuum initial data exactly when the Cartesian constraints hold. Those constraints are invariant
under the dilation by four and the change of sign of the second form.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Atoms.NormalizedWeights (scaleH scaleK)
open Extension.Classical (Sym Elliptic matrixField Cartesian.patch)
open Extension.Classical.Final (metricField metricField_apply)
open Harmonic (X)
open Initial.Physical (Constraints)
open Sobolev (axis)

local notation "S₃" => 𝓘(ℝ,X)

/-- Maximal vacuum initial data on `ℝ³` with its Cartesian topology and atlas. -/
structure SpaceData (g k : BilinearField S₃ X) : Prop where
  metric : IsRiemannian S₃ g
  complete : metric.LengthComplete
  regular : Atlas.SmoothEntries Initial.basis k
  symmetric : ∀ x : X, ∀ v w, k x v w = k x w v
  constraints : Initial.Constraints metric k

/-- The datum with the labels `ℝ³`. -/
abbrev SpaceData.datum {g k : BilinearField S₃ X} (h : SpaceData g k) : MaximalData.{0} where
  M := X
  g := g
  metric := h.metric
  complete := h.complete
  k := k
  regular := h.regular
  symmetric := h.symmetric
  constraints := h.constraints

section Matrices

variable {G K : X → Sym}

/-- The intrinsic constraints are the Cartesian ones. -/
theorem constraints_iff (hG : ContDiff ℝ ∞ G) (hK : ContDiff ℝ ∞ K) (he : Elliptic G)
    (hg : IsRiemannian S₃ (metricField G)) :
    Initial.Constraints hg (metricField K) ↔ Constraints G K := by
  have hp := Extension.Classical.Cartesian.patch hG hK he
  refine forall_congr' fun x => ?_
  rw [Extension.Classical.Cartesian.trace hg K x,Extension.Classical.Cartesian.scalar hg hp,
    Extension.Classical.Cartesian.norm_sq]
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · refine PiLp.ext fun j => ?_
    rw [← Extension.Classical.Cartesian.div hg hK hp,h]
    rfl
  · refine (Extension.Classical.Cartesian.basis x).ext fun j => ?_
    rw [Extension.Classical.Cartesian.div hg hK hp,h]
    rfl

/-- A pair of smooth fields of symmetric matrices with `I/2 ≤ G ≤ 3I/2` is maximal vacuum initial
data exactly when the Cartesian constraints hold. -/
theorem spaceData_iff (hG : ContDiff ℝ ∞ G) (hK : ContDiff ℝ ∞ K) (he : Elliptic G) :
    SpaceData (metricField G) (metricField K) ↔ Constraints G K := by
  have hg := Extension.Classical.Final.riemannian hG he
  refine ⟨fun h => (constraints_iff hG hK he hg).mp h.constraints,fun h => ⟨hg,?_,
    Extension.Classical.Cartesian.entries hK,Extension.Classical.Final.metricField_symmetric K,
      (constraints_iff hG hK he hg).mpr h⟩⟩
  have hc : hg.SequentiallyComplete := (Extension.Classical.Final.metric_complete hG he).2.1
  intro u h
  apply hc
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [hg.ofReal_dist]
  exact hN _ hm _ hn

open Extension.Classical (metricTrace normKsq divergence) in
open Extension.Radial (partial₁) in
/-- The Cartesian constraints do not depend on the sign of the second form. -/
theorem constraints_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Constraints G K) :
    Constraints G fun x => σ • K x := by
  have hk (y : X) : matrixField (fun x => σ • K x) y = σ • matrixField K y := map_smul _ _ _
  have hσ₂ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := h x
  refine ⟨?_,?_,h₃.trans ?_⟩
  · have : metricTrace (matrixField G) (matrixField fun x => σ • K x) x =
        σ * metricTrace (matrixField G) (matrixField K) x := by
      simp only [metricTrace,hk,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this,h₁,mul_zero]
  · have hd (i l j : Fin 3) : partial₁ i (fun y => matrixField (fun x => σ • K x) y l j) x =
        σ * partial₁ i (fun y => matrixField K y l j) x := by
      simp only [hk,Matrix.smul_apply]
      change fderiv ℝ (σ • fun y => matrixField K y l j) x _ = _
      rw [fderiv_const_smul_field]
      rfl
    refine PiLp.ext fun j => ?_
    have h₄ : divergence partial₁ (matrixField G) (matrixField K) x j = 0 := by rw [h₂]; rfl
    refine Eq.trans ?_ ((congrArg (σ * ·) h₄).trans (mul_zero σ))
    simp only [divergence,PiLp.toLp_apply,hd]
    simp only [hk,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm σ,mul_sub σ,Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [normKsq,hk,Matrix.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    linear_combination (-(matrixField G x)⁻¹ i a * (matrixField G x)⁻¹ j b * matrixField K x i j *
      matrixField K x a b) * hσ₂

/-- The dilated Cartesian constraints with either sign. -/
theorem constraints_dilated {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Constraints G K) :
    Constraints (scaleH G) (scaleK σ K) := by
  have he : scaleK σ K = scaleK 1 fun x => σ • K x := by
    funext x
    rw [scaleK,scaleK,mul_one,smul_smul]
  rw [he]
  exact Initial.Physical.constraints (constraints_sign hσ h)

end Matrices

section Forms

/-- The field of symmetric matrices of a field of symmetric forms. -/
def symmetricArray (h : BilinearField S₃ X) (hs : ∀ x : X, ∀ v w, h x v w = h x w v) (x : X) :
    Sym :=
  ⟨WithLp.toLp 2 fun p : Fin 3 × Fin 3 => h x (axis p.1) (axis p.2),fun _ _ => hs x _ _⟩

theorem form_ext {B C : Chart.Form X} (h : ∀ i j, B (axis i) (axis j) = C (axis i) (axis j)) :
    B = C := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i : Fin 3) : b i = axis i := by simp [b,axis]
  refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
  refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
  rw [hb,hb]
  exact h i j

variable {h : BilinearField S₃ X} (hs : ∀ x : X, ∀ v w, h x v w = h x w v)

theorem metricField_symmetricArray : metricField (symmetricArray h hs) = h := by
  funext x
  refine form_ext fun i j => ?_
  refine (metricField_apply _ x (axis i) (axis j)).trans ?_
  simp [axis,matrixField,symmetricArray]
  rfl

theorem symmetricArray_smooth (hr : Atlas.SmoothEntries Initial.basis h) :
    ContDiff ℝ ∞ (symmetricArray h hs) := by
  have hc : ContDiff ℝ ∞ (show X → Chart.Form X from h) := contDiff_iff_contDiffAt.mpr fun a => by
    have he := (Atlas.smoothEntries_iff_preferred _).mp hr a
    rwa [show chartAt X a = OpenPartialHomeomorph.refl X from rfl,
      Temporal.Interior.coefficients_refl] at he
  have hp : symmetricArray h hs = fun x => Sym.orthogonalProjectionOnto
      (WithLp.toLp 2 fun p : Fin 3 × Fin 3 => h x (axis p.1) (axis p.2)) := funext fun x =>
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (symmetricArray h hs x)).symm
  rw [hp]
  refine (ContinuousLinearMap.contDiff _).comp ((contDiff_piLp 2).mpr fun p => ?_)
  exact (hc.clm_apply contDiff_const).clm_apply contDiff_const

end Forms

/-- The dilated metric `g₀(x) = h(4x)`. -/
def dilatedMetric (h : BilinearField S₃ X) : BilinearField S₃ X :=
  fun x => (h ((4:ℝ) • x) : Chart.Form X)

/-- The dilated second form `k₀(x) = 4σl(4x)`. -/
def dilatedSecond (σ : ℝ) (l : BilinearField S₃ X) : BilinearField S₃ X :=
  fun x => (4 * σ) • (l ((4:ℝ) • x) : Chart.Form X)

theorem dilatedMetric_eq (G : X → Sym) : dilatedMetric (metricField G) = metricField (scaleH G) :=
  rfl

theorem dilatedSecond_eq (σ : ℝ) (K : X → Sym) :
    dilatedSecond σ (metricField K) = metricField (scaleK σ K) := by
  funext x
  refine form_ext fun i j => ?_
  refine Eq.trans ?_ (metricField_apply _ x (axis i) (axis j)).symm
  change (4*σ) * metricField K ((4:ℝ) • x) (axis i) (axis j) = _
  rw [metricField_apply]
  simp [axis,matrixField,scaleK]

/-- **Lemma** `st:fd039-1:normalized-initial`. If `(ℝ³,h,l)` is maximal vacuum initial data with
`I/2 ≤ h ≤ 3I/2`, so is the pair `h(4x)`, `4σl(4x)` for both signs σ. -/
theorem normalized_initial {h l : BilinearField S₃ X} (H : SpaceData h l)
    (hh : ∀ x v : X, 1/2 * ‖v‖^2 ≤ h x v v ∧ h x v v ≤ 3/2 * ‖v‖^2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    SpaceData (dilatedMetric h) (dilatedSecond σ l) ∧ ∀ x v : X,
      1/2 * ‖v‖^2 ≤ dilatedMetric h x v v ∧ dilatedMetric h x v v ≤ 3/2 * ‖v‖^2 := by
  refine ⟨?_,fun x v => hh ((4:ℝ) • x) v⟩
  have hs := H.metric.symm
  have eh := metricField_symmetricArray hs
  have el := metricField_symmetricArray H.symmetric
  have hG := symmetricArray_smooth hs ((Atlas.smoothEntries_iff_preferred _).mpr
    ((Atlas.smoothEntries_iff_preferred _).mp
      (smoothMetric_iff_entries.mp H.metric.toSmoothMetric).2.2))
  have hK := symmetricArray_smooth H.symmetric H.regular
  have he : Elliptic (symmetricArray h hs) := fun x v => by
    rw [← metricField_apply,eh]
    exact hh x v
  rw [← eh,← el,dilatedMetric_eq,dilatedSecond_eq]
  have hc : ContDiff ℝ ∞ fun x : X => (4:ℝ) • x := contDiff_const_smul _
  refine (spaceData_iff (hG.comp hc) ((hK.comp hc).const_smul _) fun x v => he _ v).mpr
    (constraints_dilated hσ ?_)
  exact (spaceData_iff hG hK he).mp (by rwa [eh,el])

end Curvature.Strategy.NormalGraph
