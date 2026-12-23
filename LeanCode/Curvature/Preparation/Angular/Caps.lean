import Curvature.Aggregation.PrefixData.Caps
import Curvature.Preparation.Initial.Caps

/-!
# Cap systems from the fixed family of partitions

For step 2 of `st:ff208-1:angular`. Let `0 < c_* ≤ 1/8` and `0 < d₀ ≤ 1/4`. The macrocaps are the
parts of the family of `st:ff208-1:caps` at the radius `d₀/2`, so their diameter is at most `d₀`.
At each scale j the centres and the weights are the centres of the family at the radius
`δ_j = c_*/√2^j` and the indicators of its parts. This gives cap systems of `st:aggregation:caps`
with `c₀ = r_* = 1` at all frequencies. The centres are `δ_j`-separated and lie in their parts, and
angles in two separated caps have distance at least `(1-2c_*)/√2^j > 0`.
-/

open Metric Set
noncomputable section

namespace Curvature.Preparation

open Aggregation (CapConstants CapSystem)
open Angular (Space Sphere)
open Initial.ScalarAssembly (Width)

variable {c d : ℝ}

/-- Half of the diameter bound `d₀ ≤ 1/4` as a radius of the family. -/
def cellRadius (hd : d ∈ Ioc (0:ℝ) (1/4)) : Width :=
  ⟨d/2,half_pos hd.1,by linarith [hd.2]⟩

/-- The radius `δ_j = c_*/√2^j` of the caps as a radius of the family. -/
def capRadius (κ : CapConstants) (j : ℕ) : Width :=
  ⟨κ.δ j,(κ.δ_mem j).1,(κ.δ_mem j).2.trans (by norm_num)⟩

/-- The constants `c_*`, `c₀ = 1`, `r_* = 1` and `d₀`. The macrocap count is the number of parts of
the family at the radius `d₀/2`. -/
def familyConstants (hc : c ∈ Ioc (0:ℝ) (1/8)) (hd : d ∈ Ioc (0:ℝ) (1/4)) : CapConstants where
  c := c
  c₀ := 1
  r := 1
  d₀ := d
  K₀ := (capPartition (cellRadius hd)).Z.card
  c_mem := hc
  c₀_mem := ⟨one_pos,le_rfl⟩
  one_le_r := le_rfl
  d₀_mem := hd
  one_le_K₀ := (capPartition (cellRadius hd)).nonempty.card_pos

/-- The cap systems s are formed from the family of `st:ff208-1:caps`. The centres and the weights
are those of the family at the radius `δ_j`, and the macrocaps are the parts at the radius `d₀/2`,
each of them once and in the same order at every scale. -/
structure IsFamily {κ : CapConstants} (s : ∀ j, CapSystem κ j) : Prop where
  centres : ∀ j, (s j).Γ = (capPartition (capRadius κ j)).Z
  weights : ∀ j (ν : (capPartition (capRadius κ j)).Z),
    (s j).η ν = ((capPartition (capRadius κ j)).cell ν).indicator fun _ => 1
  cells : ∃ e : Fin κ.K₀ ≃ (capPartition (cellRadius κ.d₀_mem)).Z,
    ∀ j k, (s j).Ω k = (capPartition (cellRadius κ.d₀_mem)).cell (e k)

/-- The parts of the family have diameter at most twice the radius. -/
theorem CapPartition.diam_cell {a : ℝ} (P : CapPartition a) (ha : 0 ≤ a) (ν : P.Z) :
    diam (P.cell ν) ≤ 2 * a := by
  have h : P.cell ν ⊆ closedBall ν.val a := fun ω hω => by
    rw [mem_closedBall,Subtype.dist_eq,dist_eq_norm]
    exact P.closed ν (subset_closure hω)
  exact (diam_mono h isBounded_closedBall).trans (diam_closedBall ha)

open Classical in
/-- The cap system at the scale `Λ = 2^j` for the constants of the family. -/
def familySystem (hc : c ∈ Ioc (0:ℝ) (1/8)) (hd : d ∈ Ioc (0:ℝ) (1/4)) (j : ℕ) :
    CapSystem (familyConstants hc hd) j :=
  let P := capPartition (capRadius (familyConstants hc hd) j)
  let R := capPartition (cellRadius hd)
  have he {ν : Sphere} (h : ν ∈ P.Z) : (fun ω => if h : ν ∈ P.Z then
      (P.cell ⟨ν,h⟩).indicator (fun _ => (1:ℝ)) ω else 0) =
        (P.cell ⟨ν,h⟩).indicator fun _ => 1 := funext fun _ => dif_pos h
  { Γ := P.Z
    η := fun ν ω => if h : ν ∈ P.Z then (P.cell ⟨ν,h⟩).indicator (fun _ => 1) ω else 0
    borel := fun ν h => (he h).symm ▸ measurable_const.indicator (P.borel ⟨ν,h⟩)
    mem := fun ν h ω => by
      rw [congrFun (he h) ω]
      exact ⟨indicator_nonneg (fun _ _ => zero_le_one) ω,
        indicator_le_self' (fun _ _ => zero_le_one) ω⟩
    sum := fun ω => by
      refine Eq.trans ?_ (P.sum_indicator ω)
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun ν _ => congrFun (he ν.property) ω
    support := fun ν h => by
      rw [he h]
      intro ω hω
      rw [mem_closedBall,Subtype.dist_eq,dist_eq_norm]
      exact P.tsupport_indicator ⟨ν,h⟩ hω
    separated := fun ν h ν' h' hne => by
      rw [Subtype.dist_eq,dist_eq_norm]
      exact (one_mul _).trans_le (P.separated ν h ν' h' hne)
    Ω := fun k => R.cell (R.Z.equivFin.symm k)
    Ω_borel := fun k => R.borel _
    Ω_disjoint := fun k k' h => R.disjoint (R.Z.equivFin.symm.injective.ne h)
    Ω_cover := (R.Z.equivFin.symm.surjective.iUnion_comp R.cell).trans R.cover
    Ω_diam := fun k => (R.diam_cell (cellRadius hd).property.1.le _).trans_eq
      (mul_div_cancel₀ d two_ne_zero) }

theorem familySystem_isFamily (hc : c ∈ Ioc (0:ℝ) (1/8)) (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    IsFamily (familySystem hc hd) where
  centres _ := rfl
  weights _ ν := funext fun _ => dif_pos ν.property
  cells := ⟨(capPartition (cellRadius hd)).Z.equivFin.symm,fun _ _ => rfl⟩

/-- At each centre its own weight is one and all other weights vanish. -/
theorem IsFamily.centre {κ : CapConstants} {s : ∀ j, CapSystem κ j} (h : IsFamily s) (j : ℕ)
    {ν : Sphere} (hν : ν ∈ (s j).Γ) : (s j).η ν ν = 1 ∧ ∀ μ ∈ (s j).Γ, μ ≠ ν → (s j).η μ ν = 0 := by
  have hν' : ν ∈ (capPartition (capRadius κ j)).Z := h.centres j ▸ hν
  have h₁ : (s j).η ν ν = 1 := by
    rw [h.weights j ⟨ν,hν'⟩]
    exact indicator_of_mem ((capPartition (capRadius κ j)).mem ⟨ν,hν'⟩) _
  refine ⟨h₁,fun μ hμ hne => ?_⟩
  have hμ' : μ ∈ (capPartition (capRadius κ j)).Z := h.centres j ▸ hμ
  rw [h.weights j ⟨μ,hμ'⟩]
  refine indicator_of_notMem (fun hm => ?_) _
  exact Set.disjoint_left.mp ((capPartition (capRadius κ j)).disjoint
    (fun he => hne (congrArg Subtype.val he) : (⟨μ,hμ'⟩ : (capPartition (capRadius κ j)).Z) ≠
      ⟨ν,hν'⟩)) hm ((capPartition (capRadius κ j)).mem ⟨ν,hν'⟩)

/-- Angles in two separated caps have distance at least `(r_*-2c_*)/√Λ`, which is positive. -/
theorem separated_distance {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) {ν ν' α α' : Sphere}
    (h : K.Separated ν ν') (hα : α ∈ K.B ν) (hα' : α' ∈ K.B ν') :
    0 < (κ.r - 2*κ.c) / √(2^j : ℝ) ∧
      (κ.r - 2*κ.c) / √(2^j : ℝ) ≤ ‖(α : Space) - α'‖ := by
  have hq : 0 < √(2^j : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h₁ : κ.r ≤ √(2^j : ℝ) * ‖(ν : Space) - ν'‖ := by
    have h₂ := h.2
    rwa [CapSystem.r,← Real.sqrt_eq_rpow] at h₂
  have h₂ := K.mem_B.mp hα
  have h₃ := K.mem_B.mp hα'
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (ν : Space) α ν'
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (α : Space) α' ν'
  rw [norm_sub_rev (ν : Space) α] at h₄
  rw [(κ.δ_eq j).1] at h₂ h₃
  have h₆ : κ.r / √(2^j : ℝ) ≤ ‖(ν : Space) - ν'‖ := (div_le_iff₀' hq).mpr h₁
  refine ⟨div_pos (by linarith [κ.c_mem.2,κ.one_le_r]) hq,?_⟩
  rw [sub_div,mul_div_assoc]
  linarith

end Curvature.Preparation
