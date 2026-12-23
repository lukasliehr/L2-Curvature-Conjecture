import Curvature.Extension.Reference.Dilated
import Curvature.Initial.Annulus.Defects.Sign
import Curvature.Initial.Cap.Data
import Curvature.Strategy.Bootstrap.Phases
import Curvature.Strategy.NormalGraph.PrefixData

/-!
# The datum sign of a cutoff input

For definition `st:fd152-4:selected`. The unsigned cutoff input is chosen before the datum sign s.
Multiplying its second form by s keeps the neighbourhood, the constraints and the size of the
input. The joined pair, its dilation and the auxiliary pair are those of the unsigned input with
the second form multiplied by s.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Selected

open Atoms.NormalizedWeights (scaleH scaleK)
open Extension.Classical (Setup ReferenceData Matrix3 matrixField project)
open Harmonic (X)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (referenceSize)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A} (D : CutoffInput p)

/-- The unsigned joined pair `(g_CE,k_CE)` with its free fields, seed and selected correction. -/
def joined : ReferenceData A := ⟨D.d.data,D.d.eta_eq.symm.trans_lt D.strict⟩

/-- The joined pair is the selected one of the cutoff input. -/
theorem joined_fields : (joined D).fields = D.w := Subsingleton.elim _ _

/-- The input with its second form multiplied by the datum sign. The witnesses are those of the
parameters p for both signs. -/
def signed (s : Sign) : CutoffInput p := if s.val = 1 then D else D.reversed

theorem signed_cases (s : Sign) :
    s.val = 1 ∧ signed D s = D ∨ s.val = -1 ∧ signed D s = D.reversed := by
  rcases s.property with h | h
  · exact Or.inr ⟨h,if_neg (by rw [h]; norm_num)⟩
  · exact Or.inl ⟨h,if_pos h⟩

/-- The signed input has the same neighbourhood and the same metric. Its second form is `s k`. -/
theorem signed_input (s : Sign) : (signed D s).d.domain = D.d.domain ∧
    (signed D s).d.g = D.d.g ∧ (signed D s).d.k = s.val • D.d.k := by
  rcases signed_cases D s with ⟨h,he⟩ | ⟨h,he⟩ <;> rw [h,he]
  · exact ⟨rfl,rfl,(one_smul _ _).symm⟩
  · exact ⟨rfl,rfl,(neg_one_smul _ _).symm⟩

/-- The Cartesian size of the input does not depend on the datum sign. -/
theorem signed_size (s : Sign) : (signed D s).d.η = D.d.η := by
  rcases signed_cases D s with ⟨-,he⟩ | ⟨-,he⟩ <;> rw [he]
  exact D.d.eta_reversed

/-- The sizes of the text: `0 ≤ δ ≤ η₁ ≤ η₀ < δ_*`. -/
theorem size_range (s : Sign) : (signed D s).d.η.toReal ≤ p.η₁ ∧ p.η₁ ≤ p.η₀ ∧ p.η₀ < A.δ_star :=
  ⟨(signed D s).small_real,p.eta_range.2.1,p.range.2⟩

/-- The physical and the auxiliary pair of the signed input. -/
theorem signed_pairs (s : Sign) : (signed D s).h = D.h ∧ (signed D s).l = s.val • D.l ∧
    (signed D s).g = D.g ∧ (signed D s).k = s.val • D.k := by
  rcases signed_cases D s with ⟨h,he⟩ | ⟨h,he⟩ <;> rw [h,he]
  · exact ⟨rfl,(one_smul _ _).symm,rfl,(one_smul _ _).symm⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := D.sign
    exact ⟨h₁,h₃.trans (neg_one_smul _ _).symm,h₂,h₄.trans (neg_one_smul _ _).symm⟩

/-- The signed physical pair is the signed dilation `(g_CE(4x),4s k_CE(4x))` of the joined pair. -/
theorem signed_dilation (s : Sign) :
    (signed D s).h = matrixField (scaleH (joined D).g) ∧
      (signed D s).l = matrixField (scaleK s.val (joined D).k) := by
  have hf : (joined D).fields = D.w := joined_fields D
  have h₁ : D.h = matrixField (scaleH (joined D).g) :=
    D.h_eq.trans (congrArg (fun w => matrixField (scaleH w.g)) hf.symm)
  have h₂ : D.l = matrixField (scaleK 1 (joined D).k) :=
    D.l_eq.trans (congrArg (fun w => matrixField (scaleK 1 w.k)) hf.symm)
  obtain ⟨e₁,e₂,-,-⟩ := signed_pairs D s
  refine ⟨e₁.trans h₁,e₂.trans ?_⟩
  rw [h₂]
  rcases s.property with h | h <;> rw [h]
  · funext x
    rw [neg_one_smul,Pi.neg_apply,matrixField,matrixField,scaleK,scaleK,mul_neg,mul_one,neg_smul]
    exact (map_neg _ _).symm
  · exact one_smul _ _

/-- The entries of the signed physical pair and of the signed auxiliary pair in `x = X/4`. -/
theorem signed_entries (s : Sign) (x : X) :
    (signed D s).h x = matrixField (joined D).g ((4:ℝ) • x) ∧
    (signed D s).l x = (4 * s.val) • matrixField (joined D).k ((4:ℝ) • x) ∧
    (signed D s).g x = 1 + p.cut.χ ((4:ℝ) • x) • (matrixField (joined D).g ((4:ℝ) • x) - 1) ∧
    (signed D s).k x = project ((signed D s).g x)
      (p.cut.χ ((4:ℝ) • x) • (4 * s.val) • matrixField (joined D).k ((4:ℝ) • x)) := by
  have hf : matrixField (joined D).g = D.g₀ ∧ matrixField (joined D).k = D.k₀ := by
    rw [ReferenceData.g,ReferenceData.k,joined_fields]
    exact ⟨rfl,rfl⟩
  obtain ⟨e₁,e₂,-,-⟩ := signed_pairs D s
  obtain ⟨-,-,h₃,h₄⟩ := Initial.Cap.fields (signed D s) x
  have h₁ : (signed D s).h x = matrixField (joined D).g ((4:ℝ) • x) := by
    rw [e₁,hf.1]
    rfl
  have h₂ : (signed D s).l x = (4 * s.val) • matrixField (joined D).k ((4:ℝ) • x) := by
    rw [e₂,hf.2,Pi.smul_apply,mul_comm,mul_smul]
    rfl
  rw [h₁] at h₃
  rw [h₂] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- The size `d_CE` of the joined pair in the weighted sums over the individual multi-indices. -/
def weight : ℝ := (referenceSize (joined D)).toReal

theorem weight_nonneg : 0 ≤ weight D := ENNReal.toReal_nonneg

theorem weight_finite : referenceSize (joined D) < ⊤ :=
  (NormalGraph.referenceSize_eq (joined D)).trans_lt (joined D).weightedSum_finite

theorem weight_eq : ENNReal.ofReal (weight D) = referenceSize (joined D) :=
  ENNReal.ofReal_toReal (weight_finite D).ne

end Curvature.Strategy.Selected
