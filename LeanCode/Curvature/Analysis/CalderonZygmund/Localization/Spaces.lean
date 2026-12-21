import Curvature.Analysis.CalderonZygmund.Setting
import Curvature.Analysis.RadialCutoff

/-!
# Weak derivative classes for localization

Definition 11.26 (`st:cz-b:setting`), items (2)–(4). The Sobolev
classes use the original Lᵖ measure and weak identities on compact
tests. The order zero equation includes the original function.
Local membership is tested on all relatively compact open subsets.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open TopologicalSpace (Opens)
open Sobolev (MultiIndex HasWeakPartial)

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens (Domain d)} {f g : Domain d → E} {p : ℝ≥0∞}

omit [NormedSpace ℝ E] in
theorem restricted_norm {S : Set (Domain d)} (hS : MeasurableSet S) (f : Domain d → E) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict S) = eLpNorm (S.indicator f) p volume :=
  (eLpNorm_indicator_eq_eLpNorm_restrict hS).symm

omit [NormedSpace ℝ E] in
theorem restricted_top (S : Set (Domain d)) (f : Domain d → E) :
    eLpNorm f ⊤ (volume.restrict S) =
      essSup (fun x => ‖f x‖ₑ) (volume.restrict S) := eLpNorm_exponent_top

def MemWkp (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E) : Prop :=
  ∀ α : MultiIndex d, (∑ i, α i) ≤ k →
    ∃ g : Domain d → E, HasWeakPartial Ω α f g ∧ MemLp g p (volume.restrict Ω)

theorem MemWkp.congr (h : MemWkp Ω k p f) (he : f =ᵐ[volume.restrict Ω] g) :
    MemWkp Ω k p g := by
  intro α hα
  obtain ⟨v,hv,hm⟩ := h α hα
  exact ⟨v,Sobolev.HasWeakDeriv.congr hv he EventuallyEq.rfl,hm⟩

theorem MemWkp.memLp [CompleteSpace E] (h : MemWkp Ω k p f) :
    MemLp f p (volume.restrict Ω) := by
  obtain ⟨v,hv,hm⟩ := h 0 (by simp)
  exact hm.ae_eq (Sobolev.weakPartial_zero_iff.mp hv).2.symm

abbrev Wkp (Ω : Opens (Domain d)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : ℝ≥0∞) :=
  {u : Lp E p (volume.restrict Ω) // MemWkp Ω k p (u : Domain d → E)}

theorem MemWkp.iff_class [CompleteSpace E] :
    MemWkp Ω k p f ↔ ∃ u : Wkp Ω E k p, f =ᵐ[volume.restrict Ω] u.val := by
  constructor
  · intro h
    have hu := h.memLp.coeFn_toLp
    exact ⟨⟨h.memLp.toLp f,h.congr hu.symm⟩,hu.symm⟩
  · rintro ⟨u,he⟩
    exact u.property.congr he.symm

def MemWloc (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E) : Prop :=
  ∀ U : Opens (Domain d), IsCompact (closure (U : Set (Domain d))) →
    closure (U : Set (Domain d)) ⊆ Ω → MemWkp U k p f

abbrev Hk (Ω : Opens (Domain d)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  Wkp Ω E k 2

def MemWcompact (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E) : Prop :=
  MemWkp ⊤ k p f ∧ ∃ K : Set (Domain d), IsCompact K ∧ f =ᵐ[volume.restrict Kᶜ] 0

theorem MemWcompact.congr (h : MemWcompact k p f) (he : f =ᵐ[volume] g) :
    MemWcompact k p g := by
  obtain ⟨hm,K,hK,hf⟩ := h
  exact ⟨hm.congr (ae_restrict_of_ae he),K,hK,EventuallyEq.trans (ae_restrict_of_ae he.symm) hf⟩

end Curvature.Elliptic.CZ
