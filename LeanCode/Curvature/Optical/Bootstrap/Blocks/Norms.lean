import Curvature.Optical.Bootstrap.Blocks.Norms.Bulk
import Curvature.Optical.Bootstrap.Blocks.Norms.Trace
import Curvature.Optical.Massive.Commutator.Parallel

/-!
# Block norms on the selected face

Steps 1 and 3 of `st:fd112-2:blocks`. The finite family of tensor
orders is fixed before the face. The order of a full tensor in
the block comparison is the total number of its slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Blocks

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace SlabField Smooth)
open Sharp.Euclidean (realSize)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)
open Massive (Admissible Xq heatCost familyCost)
open Massive.EnergyProduct (restrict)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

theorem smooth {a b : ℕ} {F : SlabField a b} {v : Time s → Lists (a+b)}
    (hF : Smooth s F) (hv : Continuous v)
    (he : ∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => A.setting.list F (t,x)) :
    let u := A.setting.list F
    let f := restrict s u
    let k := ENNReal.ofReal (heatCost (massiveCost K₀) (a+b) p)
    Admissible .sup f v ∧
    (∀ t, MemLp (fun x => f (t,x)) 2 (A.family.slice t).area) ∧
    (∀ j, StronglyMeasurable[completed s] (A.family.block p v j)) ∧
    A.comparison.B0 p f = A.family.Yq p .sup v ∧
    k⁻¹ * A.besov u ≤ A.comparison.B0 p f ∧
    A.comparison.B0 p f ≤ k * A.besov u ∧
    Xq C .two f ≤ A.besov u ∧
    ((⨆ t, realSize (1/2) (v t)) < ⊤ →
      A.besov u < ⊤ ∧ A.comparison.B0 p f < ⊤ ∧ Xq C .two f < ⊤) := by
  have hc := (Massive.Commutator.list_smooth A.setting hF).continuousOn
  have ha := admissible hc he
  obtain ⟨hl,hr,ht⟩ := face_comparison A hc hv he
  exact ⟨ha,ha.area A.family,fun j => (A.family.block_measurable p ha j).1,
    B0_eq A hc he,hl,hr,ht,finite A hc hv he⟩

/-- One constant for both time modes and any fixed finite list of ranks. -/
theorem common (K₀ : ℝ) (p : Profiles) {ι : Type*} [Fintype ι] (rank : ι → ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {C : Cutoff} {h η s : ℝ} (A : SmallFace C p K₀ h η s) (i : ι),
      (∀ {f : PlaneEvent → ListSpace (rank i)} {v : Time s → Lists (rank i)},
        ContinuousOn f (Planar.strip s) → Continuous v →
        (∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => f (t,x)) →
        (ENNReal.ofReal B)⁻¹ * A.besov f ≤ A.comparison.B0 p (restrict s f) ∧
        A.comparison.B0 p (restrict s f) ≤ ENNReal.ofReal B * A.besov f ∧
        Xq C .two (restrict s f) ≤ A.besov f) ∧
      (∀ {g : Time s × X → ListSpace (rank i)}, StronglyMeasurable g → Xq C .two g < ⊤ →
        A.comparison.P0 p g ≤ ENNReal.ofReal B * Xq C .two g) := by
  refine ⟨familyCost (massiveCost K₀) rank p,Massive.familyCost_one _ _ _,?_⟩
  intro C h η s A i
  have hk := ENNReal.ofReal_le_ofReal (Massive.heatCost_le (massiveCost K₀) rank p i)
  constructor
  · intro f v hf hv he
    obtain ⟨hl,hr,ht⟩ := face_comparison A hf hv he
    exact ⟨(mul_le_mul_left (ENNReal.inv_le_inv.mpr hk) _).trans hl,
      hr.trans (mul_le_mul_left hk _),ht⟩
  · intro g hg hp
    exact (P0_le A hg hp).trans (mul_le_mul_left hk _)

end Curvature.Optical.Bootstrap.Blocks
