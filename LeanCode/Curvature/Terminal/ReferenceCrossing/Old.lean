import Curvature.Terminal.CrossingFields.Result
import Curvature.Terminal.ReferenceCrossing.Matching

/-!
# The old frame and phases of a selected product

For `st:a20-reference-supplier:crossing`, step 3. The frame and the phases of a crossable selected
product on `[0,d)` are an old product over the lapse and the metric of the coefficient record: every
positive compact prefix has the framed cover, the phases, the chart comparison and the connection
bounds of the restricted selected product. Equality of continuous fields on `[0,d)` extends to the
closed last cap by limits from below at each fixed label.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Optical.Lapse (Framed slab)
open Optical.NormalData (fixed_angle)
open Propagation (CutDevelopment)
open Strategy.Provisional (PhasePair)

universe u v

/-- Limits from below at the closed cap. -/
theorem closed_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {T : ℝ} (hT : 0 < T) {f g : ℝ → Y}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (h : EqOn f g (Ico 0 T)) :
    EqOn f g (Icc 0 T) :=
  h.of_subset_closure hf hg Ico_subset_Icc_self (closure_Ico hT.ne).ge

/-- A frame field of a smooth framed product is continuous along each label. -/
theorem frame_continuous {S T : ℝ} (B : Framed S) (hT : T ≤ S) (μ : Fin 4) (x : X) :
    ContinuousOn (fun t => B.e μ (t,x)) (Icc 0 T) :=
  (B.e_smooth μ).continuousOn.comp (Continuous.prodMk_left x).continuousOn
    fun _ ht => ⟨⟨ht.1,ht.2.trans hT⟩,mem_univ _⟩

/-- Two framed products with one lapse and one metric on `[0,T]` and one frame on `[0,T)` have one
frame on `[0,T]`. -/
theorem closed_prefix {S T : ℝ} (B : Framed S) (B' : Framed T) (hT : T ≤ S)
    (hn : EqOn B'.n B.n (slab T)) (hg : EqOn B'.g B.g (slab T))
    (he : ∀ z : Bel.ChartPoint, z.1 ∈ Ico 0 T → B.frame z = B'.frame z) : Prefix B B' where
  le := hT
  n := hn
  g := hg
  e μ := fun z hz => closed_eq B'.length (frame_continuous B' le_rfl μ z.2)
    (frame_continuous B hT μ z.2) (fun t ht =>
      congrArg (fun b : Basis (Fin 4) ℝ Bel.ChartPoint => b μ) (he (t,z.2) ht).symm) hz.1

/-- Phases which agree on `[0,T)` agree on `[0,T]`. -/
theorem closed_phases {S T : ℝ} {B : Framed S} {B' : Framed T} (Q : PhasePair B)
    (Q' : PhasePair B') (hT : T ≤ S)
    (h : ∀ σ, ∀ t ∈ Ico 0 T, ∀ x θ, Q.u σ (t,x,θ) = Q'.u σ (t,x,θ)) :
    ∀ σ, ∀ z ∈ slab T, ∀ θ, Q.u σ (z.1,z.2,θ) = Q'.u σ (z.1,z.2,θ) := fun σ z hz θ =>
  closed_eq B'.length
    (((fixed_angle (Q.smooth σ) θ).time z.2).continuousOn.mono (Icc_subset_Icc_right hT))
    ((fixed_angle (Q'.smooth σ) θ).time z.2).continuousOn (fun t ht => h σ t ht z.2 θ) hz.1

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers} {D : PreparedInput P} {d c₁ p : ℝ}
    (Y : CutDevelopment.{0,v} D.space.datum c₁) (hY : ∀ s : Y.J, (Y.dev.datum s).P 1 < ⊤)
    (R : SelectedProduct.{u} N D d) (hd : d ≤ c₁) {w : WindowConstants}
    (W : CoefficientWindow D.coordinates Y.dev 0 p w)
include hY hd

/-- On the closed interval `[0,d]` the selected product has the lapse and the metric of the
record. -/
theorem record_match : EqOn R.product.n W.slab.n (slab d) ∧ EqOn R.product.g W.slab.h (slab d) := by
  refine ⟨fun z hz => ?_,fun z hz => ?_⟩
  · exact ((witness_match Y hY R hd hz.1).2 z.2).symm.trans (W.slab_fields z).1.symm
  · refine Eq.trans ?_ (W.slab_fields z).2.symm
    exact (congrFun ((induced_refl _).trans (witness_match Y hY R hd hz.1).1) z.2).symm

/-- **The old product.** -/
theorem old_product {Λ K Cφ H m : ℝ} {B : ℕ → ℝ} (hR : Crossable R Λ K Cφ H m B) :
    CrossingFields.OldProduct W.slab d R.product.frame R.phases.u Cφ m := fun r hr => by
  have p := R.restrict_prefix hr.1 hr.2.le
  have hm := record_match Y hY R hd W
  exact ⟨(R.restrict hr.1 hr.2.le).product,(R.restrict hr.1 hr.2.le).phases,
    ⟨p.n.trans (hm.1.mono p.subset),p.g.trans (hm.2.mono p.subset),p.frame⟩,
    fun _ _ _ _ _ => rfl,⟨(R.restrict hr.1 hr.2.le).framed.cover⟩,hR.charts r hr.1 hr.2,
    hR.connection r hr.1 hr.2⟩

end Curvature.Terminal.ReferenceCrossing
