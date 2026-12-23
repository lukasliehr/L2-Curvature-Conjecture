import Curvature.LowReference.ExportTransfer.Budgets
import Curvature.LowReference.ExportTransfer.Low
import Curvature.LowReference.ExportTransfer.MemberBounds
import Curvature.LowReference.ExportTransfer.Tests

/-!
# The Cartan bounds of an export

Lemma `st:fd180-7:cartan`. The norms of the arrays of the export are those of its normalized member
on the corresponding leaves, and the change of the clock preserves the mixed norms. The low
estimates at the size `m` with the constant `U₀` and the weak estimate of the Cartan remainder on
the member give all bounds of the export at every size `m ≤ η ≤ 1`. The constant `10U₀ + c` depends
only on `U₀`, where `c` is the constant of the weak estimate.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Cartan.Remainder (remainderArray weakSlice)
open Connection (Setting)
open Initial.Annulus (Parameters)
open LowReference.Selected
open Recovery
open Registration (UnitSlab)
open Registration.UnitTime (domain)
open Terminal (InputChoices PreparedInput)

universe u v₁ v₂ v₃

attribute [local instance] UnitSlab.carrier_nonempty

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput Q}
  {R : SelectedProduct.{u} N D₁ 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}
  {Φ₀ : FaceFamily I₀ g₀ t₀}

namespace Member

section Norms

variable (h : Member R P B₀) (b : Bool)
include h

/-- The leaves of the export correspond to those of the normalized member. -/
theorem corresponding : SameLeaves P.slab (R.exported b).framedSlab (clockTime b)
    (signedLeaf R b) := h.sameLeaves b (R.exported b).cartan.framed

/-- The norms of the derivative of `A₀` on the leaves. -/
theorem temporal_slice (q : ℝ≥0∞) (τ : domain b) : (R.exported b).framedSlab.leaves.slice q
    (grad (R.exported b).C (temporalField (R.exported b).C)) τ =
      P.slab.leaves.slice q (grad C₀ (temporalField C₀)) (clockTime b τ) :=
  (h.corresponding b).slice ((h.matched b).grad (fields_smooth C₀).2.1
    (fields_smooth (R.exported b).C).2.1 (h.matched b).fields.2.1) q τ

/-- The mixed norms of `A₀`, of its normal derivative and of `A - curl B`. -/
theorem mixed_norms (q p : ℝ≥0∞) :
    (R.exported b).framedSlab.leaves.mixed q p (temporalField (R.exported b).C) =
      P.slab.leaves.mixed q p (temporalField C₀) ∧
    (R.exported b).framedSlab.leaves.mixed q p
        (time (R.exported b).C (temporalField (R.exported b).C)) =
      P.slab.leaves.mixed q p (time C₀ (temporalField C₀)) ∧
    (R.exported b).framedSlab.leaves.mixed q p
        (curlError (R.exported b).C (R.exported b).potential.B) =
      P.slab.leaves.mixed q p (curlError C₀ B₀.B) :=
  ⟨(h.corresponding b).mixed (h.matched b).fields.2.1 q p,
    (h.corresponding b).mixed ((h.matched b).time (fields_smooth C₀).2.1
      (fields_smooth (R.exported b).C).2.1 (h.matched b).fields.2.1) q p,
    (h.corresponding b).mixed ((h.matched b).error (h.potential_sign b)) q p⟩

/-- The norms of the derivative of `A - curl B` on the leaves. -/
theorem error_meet (ps : List ℝ≥0∞) (τ : domain b) : (R.exported b).framedSlab.leaves.meet
    (grad (R.exported b).C (curlError (R.exported b).C (R.exported b).potential.B)) ps τ =
      P.slab.leaves.meet (grad C₀ (curlError C₀ B₀.B)) ps (clockTime b τ) :=
  (h.corresponding b).meet ((h.matched b).grad (curlError_smooth C₀ B₀.smooth)
    (curlError_smooth (R.exported b).C (R.exported b).potential.smooth)
      ((h.matched b).error (h.potential_sign b))) ps τ

/-- The weak norms of the Cartan remainder on the leaves. -/
theorem weak_remainder (τ : domain b) : (R.exported b).weakRemainder τ =
    weakSlice P.slab.leaves (remainderArray B₀ C₀) (clockTime b τ) :=
  ((R.exported b).weak_slice τ).trans
    ((h.corresponding b).weak ((h.matched b).remainder (h.potential_sign b)) τ)

end Norms

/-- The bounds of the export at every size `m ≤ η ≤ 1`, for a constant `c` of the weak estimate on
the normalized member. -/
theorem cartanBounds (h : Member R P B₀) (b : Bool) {U m η k : ℝ} (hl : LowEstimates P B₀ Φ₀ U m)
    (hm : m ≤ η) (hη : η ≤ 1) (hk : 0 ≤ k)
    (hw : ∀ s, weakSlice P.slab.leaves (remainderArray B₀ C₀) s ≤ ENNReal.ofReal (k * m ^ 2)) :
    (R.exported b).CartanBounds (10 * U + k) η := by
  have hU : 0 ≤ U := zero_le_one.trans hl.one_le
  have hm₀ : 0 ≤ m := hl.positive.le
  have hη₀ : 0 ≤ η := hm₀.trans hm
  have hs : m ^ 2 ≤ η ^ 2 := by gcongr
  have hs' : m ^ 2 ≤ η := by nlinarith
  have hU₂ : 0 ≤ U * m ^ 2 := by positivity
  have hk₂ : 0 ≤ k * m ^ 2 := by positivity
  -- the estimates on the export at the size `m`
  have ht (τ : domain b) := hl.product.temporal (clockTime b τ)
  simp only [Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ht
  have h₁ (τ : domain b) : (R.exported b).framedSlab.leaves.slice 2
      (grad (R.exported b).C (temporalField (R.exported b).C)) τ ≤ ENNReal.ofReal (U * m ^ 2) := by
    rw [h.temporal_slice b]
    exact ((le_self_add.trans le_add_self).trans le_self_add).trans (ht τ)
  have h₂ (τ : domain b) : (R.exported b).weakRemainder τ ≤ ENNReal.ofReal (k * m ^ 2) :=
    (h.weak_remainder b τ).trans_le (hw _)
  have h₃ : (R.exported b).arrayMixed (R.exported b).A₀ 2 (.lp ⊤) +
      (R.exported b).arrayMixed ((R.exported b).dt (R.exported b).A₀) 2 (.lp (42/13)) ≤
        ENNReal.ofReal (U * m ^ 2) := by
    rw [((R.exported b).mixed_fields 2 ⊤).1,((R.exported b).mixed_fields 2 (42/13)).2.1,
      (h.mixed_norms b 2 ⊤).1,(h.mixed_norms b 2 (42/13)).2.1]
    exact le_self_add.trans hl.product.mixed
  have h₄ : (R.exported b).remainder ≤ ENNReal.ofReal (U * m ^ 2) := by
    refine (((R.exported b).mixed_fields 2 ⊤).2.2.trans (h.mixed_norms b 2 ⊤).2.2).trans_le ?_
    have hK := le_self_add.trans (le_self_add.trans hl.wave.wave)
    rwa [FramedSlab.sizeK,whole_mixed] at hK
  have h₅ : (R.exported b).errorDerivative ≤ ENNReal.ofReal (U * m ^ 2) :=
    (R.exported b).errorDerivative_sup.trans (iSup_le fun τ =>
      (h.error_meet b [2,3] τ).trans_le (le_self_add.trans (hl.wave.error _)))
  have h₆ : (R.exported b).framedSlab.LeafBounds (R.exported b).potential (3 * U) η :=
    h.leafBounds b hl hm
  have h₇ := h.normalized b hl
  have h₈ := (R.exported b).normalized_equation h₇
  have hC : U * m ^ 2 ≤ (10 * U + k) * η ^ 2 := by
    nlinarith [mul_nonneg hU (sq_nonneg η),mul_nonneg hk (sq_nonneg η),
      mul_le_mul_of_nonneg_left hs hU]
  exact {
    leaf := (h.corresponding b).leafBounds (h.matched b) (h.potential_sign b)
      (by nlinarith [mul_le_mul_of_nonneg_left hm hU,mul_nonneg hU hη₀,mul_nonneg hk hη₀])
      (by nlinarith [mul_nonneg hU (sq_nonneg η),mul_nonneg hk (sq_nonneg η),
        mul_le_mul_of_nonneg_left hs hU]) hl.leafBounds
    normalized := h₇
    potential := h₈.1
    energy := h₈.2
    sobolev := fun τ w hw hc => by
      have hS := (h.corresponding b).sobolev τ (hl.leaf (clockTime b τ)).sobolev hw hc
      refine hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (le_of_eq ?_))
      exact congrArg (fun f => eLpNorm f 2 ((R.exported b).μ τ))
        (funext fun x => ((R.exported b).differential_length τ x hw).symm)
    temporal := by
      have hS : ⨆ s : (R.exported b).J, ((R.exported b).arraySize
          ((R.exported b).d (R.exported b).A₀) s 2 + (R.exported b).weakRemainder s) ≤
            ENNReal.ofReal (U * m ^ 2) + ENNReal.ofReal (k * m ^ 2) := iSup_le fun τ =>
        add_le_add (((R.exported b).size_temporal τ 2).trans_le (h₁ τ)) (h₂ τ)
      rw [add_assoc]
      refine (add_le_add hS h₃).trans ?_
      rw [← ENNReal.ofReal_add hU₂ hk₂,← ENNReal.ofReal_add (by positivity) hU₂]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg hU (sq_nonneg η),mul_le_mul_of_nonneg_left hs hU,
        mul_le_mul_of_nonneg_left hs hk]
    remainder := h₄.trans (ENNReal.ofReal_le_ofReal hC)
    derivative := h₅.trans (ENNReal.ofReal_le_ofReal hC)
    mixed := by
      refine (add_le_add h₃ ((R.exported b).mixed_weak.trans (iSup_le h₂))).trans ?_
      rw [← ENNReal.ofReal_add hU₂ hk₂]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg hU (sq_nonneg η),mul_le_mul_of_nonneg_left hs hU,
        mul_le_mul_of_nonneg_left hs hk]
    slice := fun τ => by
      refine ((R.exported b).slice_budget h₆ τ).trans (add_le_add_left ?_ _)
      refine (add_le_add_right (h₁ τ) _).trans ?_
      have h₀ : 0 ≤ 3 * U * η := by positivity
      rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) h₀,
        ← ENNReal.ofReal_add (by positivity) hU₂]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_le_mul_of_nonneg_left hs' hU,mul_nonneg hk hη₀]
    coulomb := R.exportSetting_coulomb b
    measurable := (R.exported b).weak_measurable }

end Member

/-- **Lemma** `st:fd180-7:cartan`. For every `U₀ ≥ 1` there is a constant `C_ca ≥ 1`, which depends
only on `U₀`, such that for every selected product of length one, for both signs and for every
normalized member with the low estimates at the size `m` and the constant `U₀` the export has all
bounds `CartanBounds` with the constant `C_ca` at every size `m ≤ η ≤ 1`. -/
theorem cartan_transfer (U₀ : ℝ) (hU : 1 ≤ U₀) :
    ∃ Cca : ℝ, 1 ≤ Cca ∧ CartanTransfer.{u,v₁,v₂,v₃} U₀ Cca := by
  obtain ⟨k,hk,hw⟩ := member_weak.{v₁,v₂,v₃} U₀ hU
  refine ⟨10 * U₀ + k,by linarith,?_⟩
  intro _ _ _ _ _ _ R b _ _ _ _ _ _ _ _ _ _ _ _ _ _ P B₀ Φ₀ m η h hl hm hη
  exact h.cartanBounds b hl hm hη hk (hw P B₀ Φ₀ h.flat hl)

end Curvature.LowReference.ExportTransfer
