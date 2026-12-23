import Curvature.LowReference.FramedReference.CutValues
import Curvature.LowReference.FramedReference.Regularity

/-!
# The quantities of a restricted selected product

For `st:a30-framed-reference:windows`. On `[0,s]` the phases of the restricted product on its
spacetime are the restricted phases. For all times `0 ≤ r ≤ s` the quantities `Φ_j(r)` and `D(r)`,
evaluated in the restricted product, are those of the original product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open FramedReference (len_inc prefix_rate referenceValue_cut)
open Initial.Annulus (Parameters)
open Strategy (Phases ReferenceLabel Slab)
open Strategy.Label
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4

universe u

theorem phases_ext {S : Slab.{u}} {P Q : Phases S} (h : P.u = Q.u) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section Zero

variable {S : Slab.{u}} (Q : Phases S) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The values at time zero do not change when the slab is restricted. -/
theorem slabValue_restrict_zero {j : ReferenceLabel} (hj : j ∈ ReferenceLabel.all) :
    slabValue (Q.restrict h₀ hs) 0 j = slabValue Q 0 j := by
  have m {ι : Type} [Fintype ι] {U : ι → S.M → ℝ} {V : ι → (S.restrict h₀ hs).M → ℝ}
      (hV : ∀ a, V a = U a ∘ S.inc h₀ hs) (q : ℝ≥0∞) :
      (S.restrict h₀ hs).slice q ((S.restrict h₀ hs).len V) 0 = S.slice q (S.len U) 0 := by
    rw [len_inc h₀ hs hV]
    exact S.restrict_slice h₀ hs q _ ⟨le_rfl,h₀.le⟩
  have hA := S.restrict_A h₀ hs
  have hA₀ := S.restrict_A₀ h₀ hs
  have hg := S.prefix_grad h₀ hs hA₀ S.A₀_smooth
  obtain ⟨h₁,h₃,h₄,h₂,h₅,h₆,h₇,h₈⟩ := slabValue_zero Q
  obtain ⟨k₁,k₃,k₄,k₂,k₅,k₆,k₇,k₈⟩ := slabValue_zero (Q.restrict h₀ hs)
  rcases Finset.mem_union.mp hj with hj | hj
  · simp only [ReferenceLabel.trial,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k₁.trans ((m (S.restrict_R h₀ hs) 2).trans h₁.symm)
    · exact k₂.trans h₂.symm
    · exact k₃.trans ((congrArg₂ (· + ·) (m hA 2)
        (m (S.prefix_full h₀ hs hA S.A_smooth) 2)).trans h₃.symm)
    · refine k₄.trans (Eq.trans ?_ h₄.symm)
      rw [m hA₀,m hg,m hg,m (S.prefix_grad h₀ hs hg (Slab.grad_smooth S.A₀_smooth))]
    · exact k₅.trans h₅.symm
    · exact k₆.trans h₆.symm
    · exact k₇.trans h₇.symm
  · exact (k₈ j hj).trans (h₈ j hj).symm

end Zero

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)
    {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a)

/-- The phases of the restricted product on its spacetime are the restricted phases. -/
theorem restrict_phases : (R.restrict h₀ hs).spacePhases = R.spacePhases.restrict h₀ hs :=
  phases_ext (S := R.slab.restrict h₀ hs) (funext fun σ => funext fun q =>
    congrArg (fun y => R.phases.u σ (R.t q.1.val,y,q.2)) (R.restrict_labelMap h₀ hs q.1))

/-- The quantities `Φ_j(r)`, `j ∈ J_ref`, `0 < r ≤ s`, are unchanged if they are evaluated in the
restricted product. -/
theorem restrict_reference {r : ℝ} (h : 0 < r) (hr : r ≤ s) {j : ReferenceLabel}
    (hj : j ∈ ReferenceLabel.all) : referenceValue (R.restrict h₀ hs).spacePhases h hr j =
      referenceValue R.spacePhases h (hr.trans hs) j :=
  (congrArg (fun Q : Phases (R.slab.restrict h₀ hs) => referenceValue Q h hr j)
    (R.restrict_phases h₀ hs)).trans (referenceValue_cut h₀ hs hr R.spacePhases R.potential h hj)

/-- The same at all times `0 ≤ r ≤ s`, with the instantaneous terms at zero. -/
theorem restrict_value {r : ℝ} (hr : r ∈ Icc 0 s) {j : ReferenceLabel}
    (hj : j ∈ ReferenceLabel.all) : slabValue (R.restrict h₀ hs).spacePhases r j =
      slabValue R.spacePhases r j := by
  rcases hr.1.eq_or_lt with rfl | h
  · exact (congrArg (fun Q : Phases (R.slab.restrict h₀ hs) => slabValue Q 0 j)
      (R.restrict_phases h₀ hs)).trans (slabValue_restrict_zero R.spacePhases h₀ hs hj)
  · exact (slabValue_eq _ h hr.2 j).trans ((R.restrict_reference h₀ hs h hr.2 hj).trans
      (slabValue_eq _ h (hr.2.trans hs) j).symm)

/-- `D(r)`, `r ≤ s`, is unchanged if it is evaluated in the restricted product. -/
theorem restrict_distortion {r : ℝ} (hr : r ≤ s) :
    (R.restrict h₀ hs).distortion r = R.distortion r :=
  iSup_congr fun x => setLIntegral_congr_fun measurableSet_Icc fun _ ht =>
    congrArg ENNReal.ofReal (prefix_rate (R.restrict_prefix h₀ hs) ⟨ht.1,ht.2.trans hr⟩ x)

end SelectedProduct

end Curvature.LowReference.Selected
