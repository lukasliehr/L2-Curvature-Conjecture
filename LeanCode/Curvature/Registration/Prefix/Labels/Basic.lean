import Curvature.Registration.ReferenceSlab.Labels
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# One label measure on the two signed clocks

Definition `st:fd180-6:labels`. The two point sources and the two
interval copies have distinct tags. The measurable structure is the
disjoint union of the Borel structures, and the interval measure
pushes forward to Lebesgue measure restricted to [0,1].
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Labels

abbrev Γ := Fin 2 ⊕ Fin 2 × unitInterval

def branch : Γ → Fin 2 := Sum.elim id Prod.fst

def sign (γ : Γ) : ℝ := if branch γ = 0 then 1 else -1

def time : Γ → unitInterval := Sum.elim (fun _ => 0) Prod.snd

def tagged (i : Fin 2) (s : unitInterval) : Γ := Sum.inr (i,s)

def ν : Measure Γ := ∑ i : Fin 2,
  (Measure.dirac (Sum.inl i : Γ) + (volume : Measure unitInterval).map (tagged i))

instance finite : IsFiniteMeasure ν := by unfold ν; infer_instance

theorem measurable_branch : Measurable branch := measurable_id.sumElim measurable_fst

theorem measurable_time : Measurable time := measurable_const.sumElim measurable_snd

theorem measurable_sign : Measurable sign :=
  Measurable.ite (measurableSet_eq_fun measurable_branch measurable_const)
    measurable_const measurable_const

theorem signed (γ : Γ) : sign γ = -1 ∨ sign γ = 1 := by unfold sign; split <;> simp

theorem tag_embedding (i : Fin 2) : MeasurableEmbedding (tagged i) := by
  have he : MeasurableEmbedding (Sum.inr : Fin 2 × unitInterval → Γ) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩
  exact he.comp (measurableEmbedding_prodMk_left i)

theorem labels_borel (A : Set Γ) :
    MeasurableSet A ↔ MeasurableSet (Sum.inl ⁻¹' A) ∧ MeasurableSet (Sum.inr ⁻¹' A) :=
  measurableSet_sum_iff

theorem time_measure :
    MeasurePreserving (Subtype.val : unitInterval → ℝ) volume (volume.restrict (Icc 0 1)) :=
  unitInterval.measurePreserving_coe

private instance labels_singletons : MeasurableSingletonClass Γ where
  measurableSet_singleton x := by
    cases x with
    | inl i => simpa using (measurableSet_singleton i).inl_image (β := Fin 2 × unitInterval)
    | inr i => simpa using (measurableSet_singleton i).inr_image (α := Fin 2)

theorem lintegral (f : Γ → ℝ≥0∞) :
    (∫⁻ γ, f γ ∂ν) = ∑ i, (f (.inl i) + ∫⁻ s, f (tagged i s)) := by
  rw [ν,lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_add_measure,lintegral_dirac,(tag_embedding i).lintegral_map]

theorem ae_labels {p : Γ → Prop} :
    (∀ᵐ γ ∂ν, p γ) ↔ ∀ i, p (.inl i) ∧ ∀ᵐ s, p (tagged i s) := by
  rw [ν,ae_finsetSum_measure_iff]
  simp only [Finset.mem_univ,forall_const,ae_add_measure_iff,ae_dirac_eq,
    eventually_pure,(tag_embedding _).ae_map_iff]

theorem mass : ν univ = 4 := by
  have h := lintegral (fun _ => 1)
  norm_num [Fin.sum_univ_two] at h
  exact h

theorem separate (i : Fin 2) :
    time (.inl i) = 0 ∧ time (tagged i 0) = 0 ∧ (Sum.inl i : Γ) ≠ tagged i 0 ∧
      ν {Sum.inl i} = 1 ∧ ν {tagged i 0} = 0 := by
  refine ⟨rfl,rfl,by simp [tagged],?_,?_⟩
  · fin_cases i <;> simp [ν,Fin.sum_univ_two,Measure.map_apply
      (tag_embedding _).measurable,tagged,Set.preimage]
  · have hh : ∀ᵐ γ ∂ν, γ ≠ tagged i 0 := by
      refine ae_labels.mpr fun j => ⟨by simp [tagged],?_⟩
      filter_upwards [Measure.ae_ne (volume : Measure unitInterval) 0] with s hs
      simp [tagged,hs]
    simpa [ae_iff] using hh

variable (terminal : Bool)

def birth (γ : Γ) : UnitTime.domain terminal :=
  ⟨UnitTime.sign terminal * (time γ).val,by
    obtain ⟨h₁,h₂⟩ := (time γ).property
    change _ ∈ Icc (UnitTime.left terminal) (UnitTime.right terminal)
    cases terminal <;> simp [UnitTime.left,UnitTime.right,UnitTime.sign]
    constructor <;> linarith⟩

theorem measurable_birth : Measurable (birth terminal) :=
  (measurable_const.mul (measurable_subtype_coe.comp measurable_time)).subtype_mk

theorem mask (γ : Γ) (s : ℝ) :
    s ∈ UnitTime.cut terminal (birth terminal γ) ↔
      s ∈ (UnitTime.domain terminal).carrier ∧
      0 ≤ UnitTime.sign terminal * (s - UnitTime.sign terminal * (time γ).val) := Iff.rfl

theorem clock_mask (γ : Γ) (s : unitInterval) :
    UnitTime.sign terminal * s.val ∈ UnitTime.cut terminal (birth terminal γ) ↔
      (time γ).val ≤ s.val := by
  have hs : UnitTime.sign terminal * s.val ∈ (UnitTime.domain terminal).carrier :=
    (birth terminal (tagged 0 s)).property
  rw [mask,and_iff_right hs]
  cases terminal <;> simp [UnitTime.sign,sub_nonneg]

def sources {terminal : Bool} {R : UnitSlab terminal} (ph : Fin 2 → UnitPhase R) :
    UnitSources ph where
  Γ := Γ
  ν := ν
  branch := branch
  branch_measurable := measurable_branch
  birth := birth terminal
  birth_measurable := measurable_birth terminal
  homogeneous := range Sum.inl
  homogeneous_birth := by
    rintro _ ⟨i,rfl⟩
    change UnitTime.sign terminal * (0 : unitInterval).val = 0
    simp

theorem source_measure {terminal : Bool} {R : UnitSlab terminal}
    (ph : Fin 2 → UnitPhase R) : (sources ph).ν = ν := rfl

end Curvature.Registration.Prefix.Labels
