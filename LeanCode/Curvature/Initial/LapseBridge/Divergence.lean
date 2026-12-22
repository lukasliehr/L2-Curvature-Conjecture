import Curvature.Initial.LapseBridge.Action
import Curvature.Initial.HeatRecovery.Laplacian

/-!
# Area divergence with one ambient slot fixed

Pull back the metric dual of the source one-form. The second
argument is a fixed ambient field, so the divergence differentiates
the entire first-index flux.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

open Atlas
open LocalLevels (level Data)
open Chart (traceL)
open RicciCoordinates (field)
local notation "D" => levels H

variable (V : TangentField Ambient Ambient) (hV : SmoothOn V (U H)) {s : ℝ} (hs : s < c H)

def dual (s : ℝ) :
    letI := ((D).embedded s).charted
    TangentField Plane (level (U H) (phase H) s) :=
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  fun x => (((D).riemannian s).flat x).symm ((D).eta (tensor H) s V x)

include hV in
theorem smooth_dual (s : ℝ) :
    letI := ((D).embedded s).charted
    letI := ((D).embedded s).manifold
    SmoothOn (dual H V s) univ := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  let h := (D).riemannian s
  let Y := (D).testOneForm ((D).sourceTensor (tensor H)) s V
  let R := (h.toSmoothMetric.lowerSlot (0 : Fin 1) (0 : Fin 1)).symm Y
  have hr : Tensor.RegularOn (finBasis ℝ Plane) ∞ R univ :=
    h.toSmoothMetric.smooth_raiseSlot _ 0 0
      ((D).testOneForm_smooth _ s V (smooth_T H) hV)
  have he : Tensor.vectorFieldEquiv Plane (level (U H) (phase H) s) R = dual H V s := by
    funext x
    letI := tangent_finite P x
    exact (LocalLevels.Reduction.raise_oneForm (h.flat x) (Y x)).trans
      (congrArg (h.flat x).symm ((D).source_testOneForm s V (tensor H) x))
  rw [← he]
  exact Tensor.smooth_vectorFieldEquiv _ isOpen_univ hr

def chartAtLevel (hs : s < c H) : OpenPartialHomeomorph (level (U H) (phase H) s) Plane :=
  PrefixLevels.leafChart (chart H).rising (D).split hs

local notation "χ" => chartAtLevel H hs

theorem dual_coords (y : Plane) (i : Fin 2) :
    letI := ((D).embedded s).charted
    vectorCoords χ (dual H V s) y i =
      ∑ j, A H i j s y * T H (X H s y) (Xj H j s y) (V (X H s y)) := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  let R := (D).riemannian s
  let x := leaf H hs y
  let Y := dual H V s
  have ha : χ ∈ maximalAtlas P ∞ (level (U H) (phase H) s) :=
    PrefixLevels.leaf_atlas (chart H).rising (D).split (smoothData H) hs
  have hx : x ∈ (χ).source := HeatRecovery.point_source (chart H).rising (smoothData H) hs y
  have hc : χ x = y := HeatRecovery.point_coord (chart H).rising (smoothData H) hs y
  have hm := R.toSmoothMetric.chart_metric ha
  have hγ : coefficients χ ((D).gamma s) = HeatRecovery.γ (g H) (f H) s :=
    HeatRecovery.coefficients (chart H).rising (smoothData H) hs
  have he := hm.coord_inverse_gram ((χ).map_source hx)
    (RicciCoordinates.basis 2) (vectorCoords χ Y (χ x)) i
  rw [RicciCoordinates.basis_repr,vectorCoords_apply ha hx] at he
  have hdual (j : Fin 2) :
      coefficients χ ((D).gamma s) (χ x) (differential ha hx (Y x)) (axis j) =
        T H (X H s y) (Xj H j s y) (V (X H s y)) := by
    rw [coefficients_apply ha hx,ContinuousLinearEquiv.symm_apply_apply]
    have hn (z) : (D).gamma s x (Y x) z = (D).eta (tensor H) s V x z := R.sharp_apply _ _
    rw [hn,(D).eta_apply,PrefixLevels.leaf_vectors (chart H).rising hs D χ ha
      (PrefixLevels.leaf_inverse (chart H).rising _ hs) x hx,hc]
    rfl
  change vectorCoords χ Y y i = _
  conv_lhs => rw [← hc,vectorCoords_apply ha hx,he]
  have hb (j : Fin 2) : RicciCoordinates.basis 2 j = axis j := by rw [RicciCoordinates.basis_apply]; rfl
  simp only [hb]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ (hdual j)
  rw [hγ,hc,HeatRecovery.γ,field,RicciCoordinates.gram_form]
  rfl

theorem density_eq (z : Plane) :
    letI := ((D).embedded s).charted
    metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ)
      (coefficients χ ((D).gamma s) z) = ρ H s z := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  have ha : χ ∈ maximalAtlas P ∞ (level (U H) (phase H) s) :=
    PrefixLevels.leaf_atlas (chart H).rising (D).split (smoothData H) hs
  have hm := ((D).riemannian s).toSmoothMetric.chart_metric ha
  have hγ : coefficients χ ((D).gamma s) = HeatRecovery.γ (g H) (f H) s :=
    HeatRecovery.coefficients (chart H).rising (smoothData H) hs
  have hz : z ∈ (χ).target := by rw [chartAtLevel,PrefixLevels.leaf_target]; trivial
  have hd := hm.symm z hz
  rw [hγ] at hd ⊢
  rw [metricDensity_of_positive _ hd (fun v hv => Parabolic.Graph.form_positive
    (Parabolic.Graph.gamma_positive ((smoothData H).positive _) _) hv)]
  exact congrArg (fun A : Mat 2 => √A.det) (RicciCoordinates.gram_form _)

include hV in
theorem div_eta (y : Plane) :
    letI := ((D).embedded s).charted
    ρ H s y * (D).divForm s ((D).eta (tensor H) s V) (leaf H hs y) =
      ∑ i, spatial i (fun z => ρ H s z *
        ∑ j, A H i j s z * T H (X H s z) (Xj H j s z) (V (X H s z))) y := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  let R := ((D).riemannian s).toSmoothMetric
  let x := leaf H hs y
  let Y := dual H V s
  let E := EuclideanSpace.basisFun (Fin 2) ℝ
  let W := fun z => metricDensity E (coefficients χ ((D).gamma s) z) • vectorCoords χ Y z
  have ha : χ ∈ maximalAtlas P ∞ (level (U H) (phase H) s) :=
    PrefixLevels.leaf_atlas (chart H).rising (D).split (smoothData H) hs
  have hx : x ∈ (χ).source := HeatRecovery.point_source (chart H).rising (smoothData H) hs y
  have hc : χ x = y := HeatRecovery.point_coord (chart H).rising (smoothData H) hs y
  have hy : MDifferentiableAt P (P).tangent (T% Y) x :=
    ((smooth_dual H V hV s).contMDiffAt univ_mem).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ W y := by
    rw [← hc]
    exact (((R.chart_metric ha).density_smooth E).contDiffAt
      ((χ).open_target.mem_nhds ((χ).map_source hx))).differentiableAt (by simp)
      |>.smul (differentiableAt_vectorCoords ha hx hy)
  have he (i : Fin 2) : (fun z => ρ H s z *
        ∑ j, A H i j s z * T H (X H s z) (Xj H j s z) (V (X H s z))) =
      (EuclideanSpace.proj i) ∘ W := by
    funext z
    change _ = (metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ)
      (coefficients χ ((D).gamma s) z) • vectorCoords χ (dual H V s) z) i
    rw [PiLp.smul_apply,smul_eq_mul,density_eq H hs,dual_coords H V hs]
  change ρ H s y * R.divergence Y x = _
  rw [R.divergence_formula ha hx hy E,hc]
  change ρ H s y * ((metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ)
    (coefficients χ ((D).gamma s) y))⁻¹ * traceL (fderiv ℝ W y)) = _
  rw [density_eq H hs,mul_inv_cancel_left₀ (ρ_pos H s y).ne',
    Chart.traceL_eq_sum _ (RicciCoordinates.basis 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,spatial,he,
    ((EuclideanSpace.proj i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
  rfl

end Curvature.Initial.LapseBridge
