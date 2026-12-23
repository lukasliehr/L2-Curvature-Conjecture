import Curvature.LowReference.ExportGeometry.Leaves

/-!
# The leaves of the export and of the framed product

For `st:fd180-6:geometry`. In the labels the leaf of the export at `τ` is the leaf of the selected
product at `qτ`, with q times its second form. This holds for every framed product with the
components of the selected product, in particular for the one of the normal record.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Coulomb.TimeRecord (Prefix)
open Export
open ExportGeometry (LeafMatch)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.Lapse (Framed)
open Registration.UnitTime (domain sign)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool)

/-- `Y(τ,x) = X(qτ,x)` on the fibres. -/
theorem exported_value (s : domain b) (x : X) :
    ((R.exported b).label s x).val = R.F (sign b * s.val,x) := R.exported_point b s.property x

theorem exported_match {B : Framed 1} (hB : Prefix R.product B) (s : domain b) :
    LeafMatch (R.exported b) s B (sign b * s.val) (sign b) := by
  have ht : sign b * s.val ∈ Icc (0:ℝ) 1 := (domain_iff b s.val).mp s.property
  obtain ⟨l₁,l₂,l₃⟩ := R.leaf_tensors.1 ⟨sign b * s.val,ht⟩
  obtain ⟨h₁,h₂⟩ := R.exported_tensors b s
  have hz (x : X) : ((sign b * s.val,x) : Bel.ChartPoint) ∈ Optical.Lapse.slab 1 :=
    ⟨ht,mem_univ x⟩
  have e₁ : B.leafMetric (sign b * s.val) = R.product.leafMetric (sign b * s.val) :=
    funext fun x => hB.g (hz x)
  have e₂ : framedSecond B (sign b * s.val) = framedSecond R.product (sign b * s.val) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    exact (Framed.product_k _ (sign b * s.val,x) v w).trans
      ((hB.k (hz x) v w).trans (Framed.product_k _ (sign b * s.val,x) v w).symm)
  refine ⟨ht,?_,?_,?_,fun x => ?_⟩
  · rcases sign_cases b with h | h <;> rw [h] <;> norm_num
  · exact h₁.trans ((R.development.product.metric_pullback R.development.space ⟨_,ht⟩).trans
      (l₁.symm.trans e₁.symm))
  · rw [e₂]
    exact h₂.trans (congrArg (sign b • ·) ((R.development.product.second_pullback
      R.development.space ⟨_,ht⟩).trans l₂.symm))
  · rw [hB.n (hz x),(R.exported_fields b).2.2.2.2.2.2.1,R.exported_value]
    exact (l₃ x).symm

/-- Every point of the spacetime is the value of the labels at its time. -/
theorem exists_label (q : R.M) : ∃ (s : domain b) (x : X), ((R.exported b).label s x).val = q :=
  ⟨⟨(R.exported b).τ q,(R.exported b).slab.values q⟩,
    ((R.exported b).label _).symm ⟨q,rfl⟩,
    congrArg Subtype.val (((R.exported b).label _).apply_symm_apply ⟨q,rfl⟩)⟩

end Curvature.LowReference.Selected.SelectedProduct
