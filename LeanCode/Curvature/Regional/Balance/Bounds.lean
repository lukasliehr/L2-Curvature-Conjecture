import Curvature.Regional.Balance.Bulk
import Curvature.Measure.Dilation

/-!
# Taking the two full suprema after the closed cuts

Lemma 120.15 (st:a20-low-transfer-masks:balance). The original
curvature bound makes every supremum finite before passing to
real numbers. A mask or an arbitrary part measurable in the
completed face cannot increase a norm.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

variable {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {B : Region} (A : Chart Z.R B)

structure Bounds : Prop where
  integrable : Integrable (fun p => B.P p (B.T₀ p)) B.initialMeasure
  initial_nonneg : 0 ≤ B.initialEnergy
  energy_lt_top : energy Z.R (Z.R.C.metric.jetTensor 0) A.D < ⊤
  flux_lt_top : flux Z.phases (Z.R.C.metric.jetTensor 0) A.D < ⊤
  energy_sq : E Z A ^ 2 ≤ 8 * (B.initialEnergy + amount Z A)
  flux_sq : F Z A ^ 2 ≤ 4 * (B.initialEnergy + amount Z A)

theorem real_square_iff {x : ℝ≥0∞} (hx : x < ⊤) {a : ℝ} (ha : 0 ≤ a) :
    x.toReal ^ 2 ≤ a ↔ x ≤ ENNReal.ofReal (√a) := by
  rw [ENNReal.le_ofReal_iff_toReal_le hx.ne (Real.sqrt_nonneg _),
    ← sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ha]

theorem amount_nonneg : 0 ≤ B.initialEnergy + amount Z A := by
  apply add_nonneg (Bel.Comparison.initial_nonneg B)
  have := bulkConstant_nonneg Z.bounds.constant
  have := Z.bounds.size.1
  unfold amount E F
  positivity

theorem time_bound (hsmall : C * η ≤ 1/2) :
    E Z A ^ 2 ≤ 8 * (B.initialEnergy + amount Z A) := by
  have he := (ENNReal.add_lt_top.mp (finite Z A)).1
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (amount_nonneg Z A)
  apply (real_square_iff he hp).mpr
  apply iSup_le
  intro r
  have hr := lt_of_le_of_lt (le_iSup (fun s : Z.R.J =>
    eLpNorm (length Z.R (Z.R.C.metric.jetTensor 0) ∘ Z.R.j s) 2
      ((Z.R.μ s).restrict (Z.R.j s ⁻¹' A.D))) r) he
  apply (real_square_iff hr hp).mp
  have H := Bel.Comparison.full_time_trace B r.val
  rw [A.time_density r] at H
  have h := H.trans (add_le_add_right (bulk_le Z A hsmall
    (Bel.Comparison.until_compact B r.val) inter_subset_left) _)
  linarith only [h]

theorem optical_bound (hsmall : C * η ≤ 1/2)
    (ht : ∀ i θ v, (A.phase (Z.phases i) θ).flux v B.omega = 1/4 *
      (faceNorm (Z.phases i) (Z.R.C.metric.jetTensor 0) A.D θ v).toReal ^ 2) :
    F Z A ^ 2 ≤ 4 * (B.initialEnergy + amount Z A) := by
  have hf := (ENNReal.add_lt_top.mp (finite Z A)).2
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (amount_nonneg Z A)
  apply (real_square_iff hf hp).mpr
  refine iSup_le fun i => iSup_le fun θ => iSup_le fun v => ?_
  have hi := (face_le Z.phases (Z.R.C.metric.jetTensor 0) A.D i θ v).trans_lt hf
  apply (real_square_iff hi hp).mp
  have H := Bel.Comparison.full_optical_trace (A.phase (Z.phases i) θ) v
  rw [ht i θ v] at H
  have h := H.trans (add_le_add_right (bulk_le Z A hsmall
    (Bel.Comparison.optical_compact _ v) inter_subset_left) _)
  linarith only [h]

namespace Bounds
variable {Z A} (h : Bounds Z A)

include h in
theorem restriction {x : ℝ≥0∞} (hx : x ≤ flux Z.phases (Z.R.C.metric.jetTensor 0) A.D) :
    x < ⊤ ∧ x.toReal^2 ≤ 4 * (B.initialEnergy + amount Z A) :=
  ⟨hx.trans_lt h.flux_lt_top,(pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono h.flux_lt_top.ne hx) 2).trans h.flux_sq⟩

include h in
theorem mask (a i : Spatial) (γ : (Z.representation a i).sources.Γ)
    (θ : Sphere) (v : ℝ) :
    let x := masked (Z.representation a i).sources (Z.R.C.metric.jetTensor 0) A.D γ θ v
    x < ⊤ ∧ x.toReal^2 ≤ 4 * (B.initialEnergy + amount Z A) :=
  h.restriction (masked_le_flux _ _ _ _ _ _)

include h in
theorem portion (i : Fin Z.n) (θ : Sphere) (v : ℝ) (U : Set ((Z.phases i).face θ v)) :
    let P := Z.phases i
    let x := eLpNorm (α := NullMeasurableSpace (P.face θ v) (P.μL θ v))
      (fun p => faceLength P (Z.R.C.metric.jetTensor 0) θ p.val) 2
      ((P.μL θ v).completion.restrict (Subtype.val ⁻¹' A.D ∩ U))
    x < ⊤ ∧ x.toReal^2 ≤ 4 * (B.initialEnergy + amount Z A) := by
  let P := Z.phases i
  let f := fun p : P.face θ v => faceLength P (Z.R.C.metric.jetTensor 0) θ p.val
  have hm : MeasurableSet ((Subtype.val : P.face θ v → Z.R.M) ⁻¹' A.D) :=
    A.compact.measurableSet.preimage measurable_subtype_coe
  have hf := ((curvature_continuous Z.R A.D).face P θ v).aestronglyMeasurable
    (μ := P.μL θ v) hm
  have he := eLpNorm_comp_measurePreserving hf (restriction_from_completion hm (P.μL θ v))
    (p := 2)
  apply h.restriction
  refine le_trans ?_ (face_le Z.phases (Z.R.C.metric.jetTensor 0) A.D i θ v)
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans_eq he

end Bounds
end Curvature.Regional.Balance
