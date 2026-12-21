import Curvature.Registration.Prefix.Labels.Basic
import Curvature.Cartan.Plancherel

/-!
# Paired source representatives on the common labels

Definition `st:fd180-6:labels`. The time-dependent pair is sampled
from a single strongly measurable version. Changing that version
on a null set has no effect on the label classes, and neither of
the two point values is read from the interval. The weighted
frequency representative vanishes at the origin for every label.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Labels

open Angular (Space)
open Atoms.Radial (W Square transform)

variable {V : Type*}

def assemble (cap : Fin 2 → V) (f : unitInterval → Fin 2 → V) : Γ → V :=
  Sum.elim cap (fun z => f z.2 z.1)

theorem assemble_cap (cap : Fin 2 → V) (f : unitInterval → Fin 2 → V) (i : Fin 2) :
    assemble cap f (.inl i) = cap i := rfl

theorem assemble_tag (cap : Fin 2 → V) (f : unitInterval → Fin 2 → V)
    (i : Fin 2) (t : unitInterval) : assemble cap f (tagged i t) = f t i := rfl

theorem assemble_congr (cap : Fin 2 → V) {f g : unitInterval → Fin 2 → V}
    (h : f =ᵐ[volume] g) : assemble cap f =ᵐ[ν] assemble cap g := by
  refine ae_labels.mpr fun i => ⟨rfl,?_⟩
  filter_upwards [h] with t ht
  exact congrFun ht i

theorem single_version {E : Type*} [TopologicalSpace E] {F : unitInterval → E}
    (hF : AEStronglyMeasurable F volume) (cap : Fin 2 → V) (pair : E → Fin 2 → V) :
    ∃ f : unitInterval → E, StronglyMeasurable f ∧ f =ᵐ[volume] F ∧
      assemble cap (pair ∘ f) =ᵐ[ν] assemble cap (pair ∘ F) :=
  ⟨hF.mk F,hF.stronglyMeasurable_mk,hF.ae_eq_mk.symm,
    assemble_congr cap (hF.ae_eq_mk.symm.fun_comp pair)⟩

theorem assemble_strong [TopologicalSpace V] [PseudoMetrizableSpace V]
    [SecondCountableTopology V] (cap : Fin 2 → V) {f : unitInterval → Fin 2 → V}
    (hf : StronglyMeasurable f) : StronglyMeasurable (assemble cap f) := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hc : Measurable cap := measurable_of_countable _
  have hs : Measurable (fun z : Fin 2 × unitInterval => f z.2 z.1) :=
    measurable_from_prod_countable_right fun i =>
      ((continuous_apply i).comp_stronglyMeasurable hf).measurable
  exact (hc.sumElim hs).stronglyMeasurable

theorem weighted_pair {E : Type*} [TopologicalSpace E] {F : unitInterval → E}
    (hF : AEStronglyMeasurable F volume) (cap : Fin 2 → W) {pair : E → Fin 2 → W}
    (hp : Continuous pair) :
    ∃ f : unitInterval → E, StronglyMeasurable f ∧ f =ᵐ[volume] F ∧
      StronglyMeasurable (assemble cap (pair ∘ f)) ∧
      assemble cap (pair ∘ f) =ᵐ[ν] assemble cap (pair ∘ F) := by
  letI : SeparableSpace Square := (Fourier.separable_square_classes volume ℂ).1
  letI : SecondCountableTopology W := W.store.toHomeomorph.isEmbedding.secondCountableTopology
  obtain ⟨f,hf,he,ha⟩ := single_version hF cap pair
  exact ⟨f,hf,he,assemble_strong cap (hp.comp_stronglyMeasurable hf),ha⟩

theorem spectral {f : Γ → W} (hf : StronglyMeasurable f) :
    ∃ g : Γ × Space → ℂ, Measurable g ∧ ∀ γ,
      g (γ,0) = 0 ∧ (f γ).rep =ᵐ[volume] (fun ξ => g (γ,ξ)) ∧
      ‖f γ‖ = lpNorm (W.weight (fun ξ => g (γ,ξ))) 2 volume ∧
      Cartan.Plancherel.profile (f γ).stored = transform (f γ) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure Space)) :=
    (Fourier.separable_square_classes volume ℝ).1
  obtain ⟨u,hu,he⟩ := Fourier.ProductL2.joint (W.store.continuous.comp_stronglyMeasurable hf)
  let g (z : Γ × Space) := (‖z.2‖ ^ 2)⁻¹ • u z
  refine ⟨g,(measurable_snd.norm.pow_const 2).inv.smul hu.measurable,fun γ => ?_⟩
  have ha : (f γ).rep =ᵐ[volume] (fun ξ => g (γ,ξ)) := by
    filter_upwards [he γ] with ξ h
    exact congrArg ((‖ξ‖ ^ 2 : ℝ)⁻¹ • ·) h.symm
  exact ⟨by simp [g],ha,W.norm_rep ha,rfl⟩

end Curvature.Registration.Prefix.Labels
