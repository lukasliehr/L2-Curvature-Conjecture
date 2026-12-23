import Curvature.LowReference.Normal.Record
import Curvature.NormalRecord.Geometry
import Curvature.NormalRecord.Potential

/-!
# Normal geometry and the transported exterior

Lemma `st:fd180-5:normal`. A provisional product of a signed datum at the numbers of
`st:fd180-5:choices` with `max(η,β) ≤ δ_pre` gives the normal record `N` with the original
parameters on the same slab, with the same labels, phases and potential. The global cutoff input
with the sign q selects `(g_o,qk_o)`, and N contains the selected datum at M. The structure
`NormalConclusions` collects all assertions: the exterior data at `2e^{2d_*}` with the fixed
witnesses, the window regularity, `D_x n ∈ C¹([0,S];L²)`, the curvature path in `H¹(dx)`, the path
of `1 - n` in the sum of the `L⁶` and gradient norms, the monotone distortion, the constant volume,
the volume radius, the comparison of the metrics, the initial frame bound `C_I ε`, and the initial
sum of (B1), (B3) and the four instantaneous terms of (B4).
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Coulomb.TimeRecord (WindowRegularity)
open Coulomb.Window (W square)
open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)
open Optical.Lapse (ReferenceBounds slab)
open Strategy.NormalGraph (curvatureArray)
open Strategy.Provisional (CurvaturePath ExteriorData)
open Strategy.Selected (joined)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ V.δpre)
    {hY : Y.Prepared V.common.cap.input} {S : ℝ} (R : Y.ProvisionalProduct.{u} hY S)

/-- The assertions of `st:fd180-5:normal`. Here `N = h.normalRecord hδ R` is the normal record at
the original parameters, and `N.datum.framed` is the product in the labels. -/
structure NormalConclusions : Prop where
  /-- The record has the slab, the labels, the phases and the potential of the given product. Its
  normal coordinates are the product map, with the same lapse, metric and frame. -/
  product : (h.normalRecord hδ R).datum.R = h.normalSlab R ∧
    (h.normalSlab R).S = R.product.slab ∧ (h.normalSlab R).label = R.product.label ∧
    (h.normalSlab R).phases = R.product.spacePhases ∧ (h.normalRecord hδ R).B = R.product.B ∧
    (∀ z ∈ slab S, (h.normalSlab R).S.coords (h.normalSlab R).label z = R.product.F z) ∧
    Coulomb.TimeRecord.Prefix R.product.product (h.normalRecord hδ R).datum.framed
  /-- The sizes of the record are those of the signed datum. -/
  sizes : (h.normalRecord hδ R).buffer = Y.db ∧ (h.normalRecord hδ R).capSize = Y.εin ∧
    (h.normalRecord hδ R).q.m = Y.m ∧ (h.normalRecord hδ R).q.η = Y.η ∧
    (h.normalRecord hδ R).q.β = Y.β
  /-- The unsigned input selects `(g_o,k_o)`. The input with the sign q on `ℝ³` is `(g_o,qk_o)`, and
  its selected pair is `(g_o,qk_o)` itself. The seed is the one of the preparation. -/
  selected : (h.normalRecord hδ R).datum.s = Y.sign ∧
    ((joined (h.normalRecord hδ R).datum.D).g = Y.datum.g ∧
      (joined (h.normalRecord hδ R).datum.D).k = Y.datum.k) ∧
    ((h.normalRecord hδ R).datum.input.d.domain = ⊤ ∧
      (h.normalRecord hδ R).datum.input.d.g = Y.datum.g ∧
      (h.normalRecord hδ R).datum.input.d.k = Y.sign.val • Y.datum.k) ∧
    ((h.normalRecord hδ R).datum.input.w.g = Y.datum.g ∧
      (h.normalRecord hδ R).datum.input.w.k = Y.sign.val • Y.datum.k) ∧
    (h.normalRecord hδ R).datum.U = (Y.prepared hY).U
  /-- The exterior data at the comparison `2e^{2d_*}` with the preparation and the exterior
  witnesses of item 1. The annuli start at the fixed radius `R_p = 2^{j_p}`. -/
  exterior : ∃ E : ExteriorData V.low.choices.toPreparation (h.normalRecord hδ R).datum.input
    (h.normalRecord hδ R).datum.threshold (2 * Real.exp (2 * V.multipliers.d))
    (h.normalRecord hδ R).datum.geometry.transported, E.J = V.low.exterior.jp
  /-- Both outputs of `st:a20-reference-unit:exterior` at the exterior witnesses of item 1. -/
  outputs : ReferenceBounds V.low.exterior (h.normalRecord hδ R).datum.normalData
  /-- The regularity of `st:fm180-3:window-regularity`. -/
  window : WindowRegularity R.product.slab R.product.label R.product.B
  /-- `D_x n ∈ C¹([0,S];L²(dx))`. -/
  lapse_gradient : (h.normalRecord hδ R).datum.framed.GradientPath
  /-- The curvature entries in `(T,∂₁,∂₂,∂₃)` form a continuous path in `H¹(dx)`. The space `W`
  has the square-sum norm. -/
  curvature : CurvaturePath (h.normalRecord hδ R).datum.framed ∧
    ∃ F : ℝ → W 1 (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4 × Fin 4)), ContinuousOn F (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, W.value 1 (F t) =ᵐ[volume]
        curvatureArray (h.normalRecord hδ R).datum.framed t
  /-- `1 - n` is a `C¹` path in the sum of the `L⁶` and gradient `L²` norms. -/
  lapse : (h.normalRecord hδ R).datum.LapsePath
  /-- `0 ≤ D(r) ≤ D(S) ≤ d_*`. -/
  distortion : ∀ r ∈ Icc 0 S, (h.normalRecord hδ R).distortion r = R.product.distortion r ∧
    0 ≤ R.product.distortion r ∧ R.product.distortion r ≤ R.product.distortion S ∧
    R.product.distortion S ≤ ENNReal.ofReal V.multipliers.d
  /-- `dμ_t = dμ_r`, in particular for `r = 0`. -/
  volume : ∀ t r (ht : t ∈ Icc 0 S) (hr : r ∈ Icc 0 S),
    volumeMeasure ((h.normalRecord hδ R).datum.framed.leaf_riemannian ht) =
      volumeMeasure ((h.normalRecord hδ R).datum.framed.leaf_riemannian hr)
  /-- `v(Σ_t,g_t,1) ≥ ½e^{-3d_*}`. -/
  radius : ∀ t (ht : t ∈ Icc 0 S),
    ENNReal.ofReal (1/2 * Real.exp (-(3 * V.multipliers.d))) ≤ R.product.slab.maximal.v ⟨t,ht⟩ ∧
      ENNReal.ofReal (1/2 * Real.exp (-(3 * V.multipliers.d))) ≤
        volumeRadius ((h.normalRecord hδ R).datum.framed.leaf_riemannian ht) 1
  /-- `½I ≤ e^{-2d_*}g₀ ≤ g_t ≤ e^{2d_*}g₀ ≤ 2I`. -/
  metric : ∀ t ∈ Icc 0 S, ∀ x v : X,
    1/2 * ‖v‖^2 ≤ Real.exp (-(2 * V.multipliers.d)) *
      (h.normalRecord hδ R).datum.framed.g (0,x) v v ∧
    Real.exp (-(2 * V.multipliers.d)) * (h.normalRecord hδ R).datum.framed.g (0,x) v v ≤
      (h.normalRecord hδ R).datum.framed.g (t,x) v v ∧
    (h.normalRecord hδ R).datum.framed.g (t,x) v v ≤
      Real.exp (2 * V.multipliers.d) * (h.normalRecord hδ R).datum.framed.g (0,x) v v ∧
    Real.exp (2 * V.multipliers.d) * (h.normalRecord hδ R).datum.framed.g (0,x) v v ≤ 2 * ‖v‖^2
  /-- The sum of (S5) is at most `C_I ε`. The traces are those of the potential of the product. -/
  initial_frame : R.product.slab.InitialFrame S R.product.B
    (fun b z => R.product.slab.grad R.product.B b (R.product.slab.X (0,z)))
    (fun b z => R.product.slab.grad (R.product.slab.full R.product.B) b
      (R.product.slab.X (0,z))) (V.low.CI * Y.ε)
  /-- The initial sum of (B1), (B3) and the four instantaneous terms of (B4) is at most ε. -/
  initial_sum : R.product.slab.slice 2 (R.product.slab.len R.product.slab.R) 0 +
    (R.product.slab.slice 2 (R.product.slab.len R.product.slab.A) 0 +
      R.product.slab.slice 2 (R.product.slab.len (R.product.slab.full R.product.slab.A)) 0) +
    (R.product.slab.slice 4 (R.product.slab.len R.product.slab.A₀) 0 +
      R.product.slab.slice 2 (R.product.slab.len (R.product.slab.grad R.product.slab.A₀)) 0 +
      R.product.slab.slice 3 (R.product.slab.len (R.product.slab.grad R.product.slab.A₀)) 0 +
      R.product.slab.slice (3 / 2)
        (R.product.slab.len (R.product.slab.grad (R.product.slab.grad R.product.slab.A₀))) 0) ≤
          ENNReal.ofReal Y.ε

/-- The selected input of the record is the input of the signed preparation. -/
theorem normal_input : (h.normalRecord hδ R).datum.input = (Y.prepared hY).input :=
  Y.unsigned_signed hY

/-- The quantity `D(r)` of the record is the one of the product. -/
theorem normal_distortion {r : ℝ} (hr : r ∈ Icc 0 S) :
    (h.normalRecord hδ R).distortion r = R.product.distortion r := by
  refine iSup_congr fun x => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  exact congrArg ENNReal.ofReal (LowReference.FramedReference.prefix_rate R.product.label_prefix
    ⟨ht.1,ht.2.trans hr.2⟩ x)

/-- **Lemma** `st:fd180-5:normal`. Take the choices of `st:fd180-5:choices` and a provisional
product of `st:fd180-6:datum` for the same parameters, with `max(η,β) ≤ δ_pre`. Then
`h.normalRecord hδ R` is the normal record with the original parameters on this product, and all
assertions of the lemma hold. -/
theorem normal_geometry : h.NormalConclusions hδ R where
  product := ⟨rfl,rfl,rfl,rfl,((h.normalRecord hδ R).potential_unique R.product.potential).symm,
    fun _ hz => R.product.coords_eq hz,R.product.label_prefix⟩
  sizes := by
    obtain ⟨-,h₁,h₂,h₃⟩ := h.datumNumbers_eq Y
    exact ⟨(Y.unsigned_size hY).2.1,(Y.unsigned_size hY).2.2,h₁,h₂,h₃⟩
  selected := by
    have he := h.normal_input hδ R
    refine ⟨rfl,Y.unsigned_fields hY,?_,?_,(h.signed_seed hδ).symm⟩
    · rw [he]
      exact LowReference.Selected.signedInput_fields Y.datum Y.sign
    · rw [he]
      exact LowReference.Selected.signedInput_fields_unique Y.datum Y.sign _
  exterior := ⟨(h.normalRecord hδ R).exteriorData,rfl⟩
  outputs := (h.normalRecord hδ R).outputs
  window := R.product.regularity R.provisional.time
  lapse_gradient := (h.normalRecord hδ R).datum.gradient_path
  curvature := by
    refine ⟨(h.normalRecord hδ R).datum.curvature_path,?_⟩
    obtain ⟨F,hF,he⟩ := (h.normalRecord hδ R).datum.curvature_path
    exact ⟨fun t => square 1 _ (F t),(square 1 _).continuous.comp_continuousOn
      ((Connection.Temporal.path_zero_iff R.product.positive.le).mp hF),he⟩
  lapse := (h.common.cap.exterior (h.normalRecord hδ R).datum
    (h.distortion.trans V.common.d₀_le.2.2.2.2)
    ((h.datum_sizes hδ).2.2.1.trans V.common.m₀_le.2.2)).2.1
  distortion r hr := by
    have hS : S ∈ Icc 0 S := ⟨R.product.positive.le,le_rfl⟩
    refine ⟨h.normal_distortion hδ R hr,zero_le,?_,R.provisional.shear S hS⟩
    rw [← h.normal_distortion hδ R hr,← h.normal_distortion hδ R hS]
    exact (h.normalRecord hδ R).distortion_mono hr.2
  volume _ _ ht hr := (h.normalRecord hδ R).volume_eq ht hr
  radius _ ht := (h.normalRecord hδ R).radius ht
  metric t ht x v := by
    obtain ⟨h₁,h₂⟩ := (h.normalRecord hδ R).metric_exp ht x v
    obtain ⟨-,h₃,h₄⟩ := (h.normalRecord hδ R).initial_le x
    have h₅ := abs_le.mp ((h₄ v).trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖v‖)))
    set G := (h.normalRecord hδ R).datum.framed.g (0,x) v v
    have hd := h.tolerance
    have hp := Real.exp_pos (2 * V.multipliers.d)
    have hv := sq_nonneg ‖v‖
    have hG : 3/4 * ‖v‖^2 ≤ G := by linarith [h₅.1]
    have hG' : G ≤ 5/4 * ‖v‖^2 := by linarith [h₅.2]
    have hG₀ : 0 ≤ G := le_trans (by positivity) hG
    have he : 3/4 ≤ Real.exp (-(2 * V.multipliers.d)) := by
      rw [Real.exp_neg,le_inv_comm₀ (by norm_num) hp]
      exact hd.trans_eq (by norm_num)
    refine ⟨?_,h₁,h₂,?_⟩
    · calc 1/2 * ‖v‖^2 ≤ 3/4 * (3/4 * ‖v‖^2) := by linarith
        _ ≤ Real.exp (-(2 * V.multipliers.d)) * G := by gcongr
    · calc Real.exp (2 * V.multipliers.d) * G ≤ 4/3 * (5/4 * ‖v‖^2) := by gcongr
        _ ≤ 2 * ‖v‖^2 := by linarith
  initial_frame := R.product.initialFrame_at V.low.one_le_CI Y.scales.2.2.2.2.2.1 (Y.buffer_le hY)
  initial_sum := (LowReference.FramedReference.instantaneous_le (S := R.product.slab)
    (B := R.product.B)).trans (R.product.initial.trans
      (ENNReal.ofReal_le_ofReal (Y.buffer_le hY)))

end Curvature.NormalRecord.PrefixParameters.Admissible
