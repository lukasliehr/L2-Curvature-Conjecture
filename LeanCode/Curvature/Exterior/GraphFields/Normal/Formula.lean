import Curvature.Exterior.GraphFields.Normal.Bounds
import Curvature.Exterior.GraphJets.Equation.Second
import Curvature.Elliptic.DifferenceQuotient.Flux
import Curvature.Optical.JetDifference

/-!
# Smooth graph normal and its orientation

Lemma 70.13 (`st:fd094-1:graph-fields`). The open domain allows
arbitrary nearby matrices. On the compact symmetric range, the
orthogonality equation determines the conormal up to a scalar.
The future condition fixes its sign and the unit condition fixes
its magnitude.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphFields.Normal

open Einstein (X Mat SpatialVector point eta spacePart)
open GraphJets (θ state state_mem)
open GraphJets.Coefficients (State K K_subset K_compact)
open RicciCoordinates (form)
open Sobolev (axis)
open Interior (O)
open Optical.JetProducts (jet)

def U : Set State := {P | P.1.det ≠ 0 ∧ 0 < denominator P}

private def regular : Set State := {P | P.1.det ≠ 0}

theorem conormal_smooth : ContDiff ℝ ∞ (fun P : State => conormal P.2) :=
  Einstein.spacetime.contDiff.comp (contDiff_const.prodMk contDiff_snd.neg)

private theorem raised_smooth : ContDiffOn ℝ ∞ raised regular := by
  have hi : ContDiffOn ℝ ∞ (fun P : State => P.1⁻¹) regular :=
    MatrixBounds.smooth_inverse contDiffOn_fst fun _ hp => hp
  exact ((Elliptic.DifferenceQuotient.matrixAction 4).contDiff.comp_contDiffOn hi).clm_apply
    conormal_smooth.contDiffOn

private theorem denominator_smooth : ContDiffOn ℝ ∞ denominator regular :=
  (conormal_smooth.contDiffOn.inner ℝ raised_smooth).neg

theorem opened : IsOpen U := by
  have ho : IsOpen regular := (isOpen_det_ne_zero (Fin 4)).preimage continuous_fst
  exact denominator_smooth.continuousOn.isOpen_inter_preimage ho isOpen_Ioi

theorem subset : K ⊆ U := fun _ h => ⟨(K_subset h).1,positive h⟩

theorem smooth : ContDiffOn ℝ ∞ normal U := by
  have hr : U ⊆ regular := fun _ h => h.1
  have hs : ContDiffOn ℝ ∞ (fun P => √(denominator P)) U :=
    (denominator_smooth.mono hr).sqrt fun _ h => h.2.ne'
  exact (hs.inv fun _ h => (Real.sqrt_pos.mpr h.2).ne').neg.smul (raised_smooth.mono hr)

theorem bounded (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P ∈ K, jet m normal P ≤ B :=
  Optical.JetProducts.compact opened K_compact subset smooth m

theorem flat_mem : (eta.val,(0:SpatialVector)) ∈ K :=
  ⟨Einstein.symm _,by norm_num,by norm_num⟩

theorem flat : normal (eta.val,0) = axis 0 := by
  have hc : conormal 0 = axis 0 := by
    rw [conormal, neg_zero]
    exact Einstein.spacetime_time
  have hr : raised (eta.val,0) = -axis 0 := by
    change euclideanOperator eta.val⁻¹ (conormal 0) = _
    rw [Einstein.eta_inv, hc, euclideanOperator_apply]
    ext i
    cases i using Fin.cases <;>
      simp [eta, Einstein.symmetric, Matrix.mulVec_diagonal, axis]
  rw [normal, denominator, hr]
  change -(√(-⟪conormal 0,-axis (0:Fin 4)⟫))⁻¹ • -axis 0 = axis 0
  simp [hc, inner_neg_right]

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem actual (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8)) :
    d.graphNormal Y t z = normal (state d Y t z) := by
  let P := state d Y t z
  let N := d.graphNormal Y t z
  let a := -form P.1 N (axis 0)
  have hp : P ∈ K := state_mem d h ht hz
  have ha : 0 < a := neg_pos.mpr (h.future t ht z hz)
  have he : N = (-a) • raised P := by
    apply (RicciCoordinates.form_invertible (K_subset hp).1).injective
    apply ContinuousLinearMap.ext
    intro v
    rw [map_smul,smul_apply,smul_eq_mul,raised_pair hp]
    unfold a
    rw [neg_neg]
    exact GraphJets.normal_covector h ht hz v
  have hs : a^2 * denominator P = 1 := by
    have hu : form P.1 N N = -1 := h.unit t ht z hz
    simp only [he,map_smul,smul_apply,smul_eq_mul,raised_pair hp] at hu
    rw [denominator,conormal_pair]
    linarith only [hu]
  have hd : denominator P = (a⁻¹)^2 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right hs
  change N = normal P
  rw [normal,hd,Real.sqrt_sq (inv_nonneg.mpr ha.le),inv_inv]
  exact he

theorem induced (d : Comparison p η f j c τ M C) (Y : ℝ × SpatialVector → SpatialVector)
    (t : ℝ) (z : SpatialVector) :
    d.graphMetric Y t z = GraphBounds.induced (state d Y t z).1 (state d Y t z).2 := by
  rw [d.graphMetric_induced,state,GraphJets.slope_eq]

theorem flat_metric : GraphBounds.induced eta.val 0 = 1 := by
  rw [GraphBounds.flat]
  ext i j
  simp

end Curvature.Exterior.GraphFields.Normal
