import Curvature.Einstein.Coordinates
import Curvature.Einstein.IntegralNorms
import Curvature.Weighted.Identification
import Curvature.Weighted.Ordered
import Curvature.Sobolev.ComplexTests

/-!
# Euclidean array norms and increments at infinity

Definition `st:einstein-b:end-class`. The pointwise coefficient metric
on `Sym 4` is the operator norm. Function estimates use all sixteen
entries, in the Euclidean subspace of symmetric matrices. Increment
regularity does not impose global square integrability of either value.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Weighted

open Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Region} {s : ℕ} {f : X → E}

theorem LocalSobolev.linear (hf : LocalSobolev Ω s f) (T : E →L[ℝ] F) :
    LocalSobolev Ω s (T ∘ f) := by
  refine ⟨fun K hK hk => (hf.localL2 K hK hk).continuousLinearMap_comp T,fun α => ?_⟩
  exact ⟨T ∘ derivative Ω α.val f,fun K hK hk =>
    (hf.derivative_local α K hK hk).continuousLinearMap_comp T,
    HasWeakDeriv.postcomp (hf.weak α) T⟩

theorem LocalSobolev.derivative_linear (hf : LocalSobolev Ω s f) (T : E →L[ℝ] F) (α : JetIndex s) :
    derivative Ω α.val (T ∘ f) =ᵐ[vol Ω] T ∘ derivative Ω α.val f :=
  derivative_unique (HasWeakDeriv.postcomp (hf.weak α) T)

theorem LocalSobolev.ordered_linear (hf : LocalSobolev Ω s f) (T : E →L[ℝ] F)
    {j : ℕ} (hj : j ≤ s) :
    ∀ᵐ x ∂vol Ω, ∀ σ, ordered Ω j (T ∘ f) x σ = T (ordered Ω j f x σ) := by
  apply ae_all_iff.mpr
  intro σ
  exact hf.derivative_linear T ⟨multiplicity σ,mem_indices.mpr
    ((degree_multiplicity σ).trans_le hj)⟩

theorem MemSobolev.linear (hf : MemSobolev Ω s f) (T : E →L[ℝ] F) :
    MemSobolev Ω s (T ∘ f) := by
  refine ⟨hf.1.linear T,unweightedNorm_finite_iff.mpr fun α => ?_⟩
  rw [eLpNorm_congr_ae (hf.1.derivative_linear T α)]
  have hm : MemLp (derivative Ω α.val f) 2 (vol Ω) :=
    ⟨(hf.1.derivative_local α).aestronglyMeasurable,unweightedNorm_finite_iff.mp hf.2 α⟩
  exact (hm.continuousLinearMap_comp T).2

end Curvature.Weighted

namespace Curvature.Einstein.EndClass

open Weighted

abbrev Domain := Sobolev.Domain 3
abbrev Fibre := ↥(entrySpace 4)
abbrev Field := Domain → Sym 4

def values (g : Field) : Domain → Fibre := entryEquiv 4 ∘ g

def increment (g₀ g : Field) : Domain → Fibre := values g - values g₀

def MemIncrement (Ω : Weighted.Region) (s : ℕ) (g₀ g : Field) : Prop :=
  MemSobolev Ω s (increment g₀ g)

theorem increment_apply (g₀ g : Field) (x : Domain) :
    increment g₀ g x = entryEquiv 4 (g x - g₀ x) := (map_sub (entryEquiv 4) _ _).symm

theorem increment_shift (g₀ g k : Field) : increment (g₀ + k) (g + k) = increment g₀ g := by
  funext x
  rw [increment_apply,increment_apply,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]

theorem mem_shift (Ω : Weighted.Region) (s : ℕ) (g₀ g k : Field) :
    MemIncrement Ω s (g₀ + k) (g + k) ↔ MemIncrement Ω s g₀ g := by
  rw [MemIncrement,MemIncrement,increment_shift]

theorem norm_increment (g₀ g : Field) (x : Domain) :
    ‖increment g₀ g x‖ ^ 2 = ∑ i, ∑ j, ((g x).val i j - (g₀ x).val i j)^2 := by
  rw [increment_apply,norm_entryEquiv,entryNorm_sq]
  rfl

theorem norm_values (g : Field) (x : Domain) :
    ‖values g x‖ ^ 2 = ∑ i, ∑ j, ((g x).val i j)^2 := entryNorm_sq _

theorem distance_le_increment (g₀ g : Field) (x : Domain) :
    dist (g x) (g₀ x) ≤ ‖increment g₀ g x‖ := by
  rw [dist_eq_norm,increment_apply,norm_entryEquiv]
  exact op_le_entryNorm _

variable {Ω : Weighted.Region} {s : ℕ} {g₀ g : Field}

theorem mem_values_iff : MemSobolev Ω s (values g) ↔ MemSobolev Ω s g := by
  refine ⟨fun hg => ?_,fun hg => hg.linear (entryEquiv 4).toContinuousLinearMap⟩
  simpa only [values,Function.comp_def,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hg.linear (entryEquiv 4).symm.toContinuousLinearMap

theorem mem_increment_iff : MemIncrement Ω s g₀ g ↔ MemSobolev Ω s (g - g₀) := by
  rw [← mem_values_iff]
  have he : increment g₀ g = values (g - g₀) := funext (increment_apply g₀ g)
  rw [MemIncrement,he]

theorem ordered_zero (g : Field) (x : Domain) (σ : StringIndex 0) :
    ordered Ω 0 (values g) x σ = entryEquiv 4 (g x) :=
  Weighted.ordered_zero σ Ω (values g) x

theorem entry_derivatives (hg : LocalSobolev Ω s g) (α : JetIndex s) :
    ∀ᵐ x ∂vol Ω, derivative Ω α.val (values g) x =
      entryEquiv 4 (derivative Ω α.val g x) :=
  hg.derivative_linear (entryEquiv 4).toContinuousLinearMap α

theorem entry_ordered (hg : LocalSobolev Ω s g) {j : ℕ} (hj : j ≤ s) :
    ∀ᵐ x ∂vol Ω, ‖ordered Ω j (values g) x‖ ^ 2 =
      ∑ σ : StringIndex j, ∑ i, ∑ k, ((ordered Ω j g x σ).val i k) ^ 2 := by
  filter_upwards [hg.ordered_linear (entryEquiv 4).toContinuousLinearMap hj] with x hx
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun σ _ => by
    change ‖ordered Ω j ((entryEquiv 4).toContinuousLinearMap ∘ g) x σ‖ ^ 2 = _
    rw [hx]
    exact entryNorm_sq _

theorem norm_coordinates {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {f : Domain → E} (hf : LocalSobolev Ω s f)
    (b : OrthonormalBasis ι ℝ E) :
    unweightedNorm Ω s f ^ 2 =
      ∑ i, ∑ α : JetIndex s, eLpNorm (derivative Ω α.val (coordinate b i ∘ f)) 2 (vol Ω) ^ 2 := by
  rw [unweightedNorm_sq,unweightedSq_coordinates b hf]
  rfl

theorem lp_values (g : Field) (Ω : Weighted.Region) :
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ → eLpNorm (values g) p (vol Ω) =
      (∫⁻ x, ENNReal.ofReal (entryNorm (g x)) ^ p.toReal ∂vol Ω) ^ (1 / p.toReal)) ∧
    eLpNorm (values g) ⊤ (vol Ω) =
      essSup (fun x => ENNReal.ofReal (entryNorm (g x))) (vol Ω) := by
  simpa only [← ofReal_norm,values,Function.comp_apply,norm_entryEquiv] using
    norm_formulas (vol Ω) (values g)

end Curvature.Einstein.EndClass
