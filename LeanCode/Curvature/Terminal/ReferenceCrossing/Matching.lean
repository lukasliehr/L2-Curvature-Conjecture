import Curvature.Registration.CommonStrip
import Curvature.Terminal.Entry.Result
import Curvature.Terminal.PreparedDatum.Fields
import Curvature.Terminal.ReferenceCrossing.Basic

/-!
# Matching a long development with the old reference products

For `st:a20-reference-supplier:crossing`, steps 1 and 2. A development of the datum over a closed
interval with finite size `P₁` and a selected product on `[0,d]` have the same leaf metrics and the
same lapse in the labels on the closed interval `[0,d]`. So the comparison and the Ricci bound of
the selected products hold for the long development at every time before the supremum b of their
endpoints, and the coefficient lemma gives one record on `[0,b+r]` with the comparison `2Λ` and the
slice constants `C_S = max(1,(4/√3)(2Λ)^{3/2})` and `K_fr = 2K`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Propagation (CutDevelopment)
open Restart.GraphSlab (interval lengthSup)

local notation "S₃" => 𝓘(ℝ,X)

universe u v

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers} {D : PreparedInput P} {d c₁ : ℝ}
    (Y : CutDevelopment.{0,v} D.space.datum c₁) (hY : ∀ s : Y.J, (Y.dev.datum s).P 1 < ⊤)
    (R : SelectedProduct.{u} N D d) (hd : d ≤ c₁)
include hY hd

/-- The leaf metrics and the lapse agree in the labels on the closed interval `[0,d]`. -/
theorem witness_match {r : ℝ} (hr : r ∈ Icc 0 d) :
    Y.dev.product.metric r = R.development.product.metric r ∧
      ∀ x, Y.dev.product.rate x r = R.development.product.rate x r := by
  letI : MeasurableSpace R.M := borel R.M
  haveI : BorelSpace R.M := ⟨rfl⟩
  exact Y.dev.common_product R.development Y.clock Y.admissible R.framed.smooth
    R.framed.admissible (fun _ _ _ => Or.inl (Or.inl (hY _))) r
    ⟨Y.carrier.ge ⟨hr.1,hr.2.trans hd⟩,hr⟩

/-- The Ricci bound of a leaf of the selected product holds on the leaf of the long development at
the same time. -/
theorem witness_ricci {K : ℝ} (s : Y.J) (s' : interval R.positive) (h : s.val = s'.val)
    (hK : Coulomb.IsRicci (R.development.datum s').metric K) :
    Coulomb.IsRicci (Y.dev.datum s).metric K := by
  let e : (Y.dev.datum s).M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ (R.development.datum s').M :=
    (Y.dev.slice s).symm.trans (R.development.slice s')
  have h₁ := Y.dev.product.metric_pullback Y.dev.space s
  have h₂ := R.development.product.metric_pullback R.development.space s'
  have h₃ : R.development.product.metric s'.val = Y.dev.product.metric s.val := by
    rw [h]
    exact (witness_match Y hY R hd s'.property).1.symm
  have he : inducedField S₃ S₃ e (R.development.datum s').g = (Y.dev.datum s).g := by
    refine (IsometricPullback.induced_comp (Y.dev.slice s).symm.contMDiff
      (R.development.slice s').contMDiff _).symm.trans ?_
    refine Eq.trans ?_ (Entry.induced_symm (Y.dev.slice s) _)
    exact congrArg (inducedField S₃ S₃ (Y.dev.slice s).symm) (h₂.symm.trans (h₃.trans h₁))
  exact BufferWindow.ricci_pull e (Y.dev.datum s).metric (R.development.datum s').metric he hK

end Curvature.Terminal.ReferenceCrossing
