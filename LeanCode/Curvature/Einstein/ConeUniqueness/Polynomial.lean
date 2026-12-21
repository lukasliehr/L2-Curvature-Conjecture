import Curvature.Einstein.ConeUniqueness.State
import Curvature.Einstein.Reduction.Rows

/-!
# Linearizing differences of the polynomial source

For `st:a3-end-wave:cones` (2), read symmetric matrices in an
orthonormal basis for the norm of all entries. Differences of products
are expanded one factor at a time. Only the two endpoint matrices
are inverted, so the argument does not require invertibility along
a segment joining them.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

namespace Difference

def coordinates : Sym 4 ≃L[ℝ] Eucl 10 :=
  Reduction.decode.symm.trans Reduction.basis.repr.toContinuousLinearEquiv

def column (g h : X → Sym 4) (x : X) := coordinates (g x - h x)

def readValue : Inputs 10 →L[ℝ] Mat 4 :=
  (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.comp
    (coordinates.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))

def readFirst (a : Fin 4) : Inputs 10 →L[ℝ] Mat 4 :=
  (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.comp
    (coordinates.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)))

def invDiff (g h : X → Sym 4) (i j : Fin 4) (x : X) : Inputs 10 →L[ℝ] ℝ :=
  -(∑ a, ∑ b, ((g x).val⁻¹ i a * (h x).val⁻¹ b j) • (entry 4 a b).comp readValue)

variable {D : Set X} {g h : X → Sym 4} {x : X}

theorem invDiff_smooth (hg : ContDiffOn ℝ ∞ g D) (hgd : MapsTo g D regular)
    (hh : ContDiffOn ℝ ∞ h D) (hhd : MapsTo h D regular) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (invDiff g h i j) D :=
  (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((inverse_entry hg hgd i a).mul (inverse_entry hh hhd b j)).smul contDiffOn_const).neg

theorem invDiff_apply (hg : g x ∈ regular) (hh : h x ∈ regular) (i j : Fin 4) :
    invDiff g h i j x (inputs D (column g h) x) = (g x).val⁻¹ i j - (h x).val⁻¹ i j := by
  have he : readValue (inputs D (column g h) x) = (g x).val - (h x).val :=
    congrArg Subtype.val (coordinates.symm_apply_apply (g x - h x))
  have hi : (g x).val⁻¹ * ((g x).val - (h x).val) * (h x).val⁻¹ = (h x).val⁻¹ - (g x).val⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,((matrix_inverse_smooth _).2.2 _ (det_ne_zero hg)).2,
      Matrix.one_mul,Matrix.mul_assoc,((matrix_inverse_smooth _).2.2 _ (det_ne_zero hh)).1,
      Matrix.mul_one]
  rw [← neg_sub,← Matrix.sub_apply,← hi,invDiff,neg_apply]
  apply congrArg Neg.neg
  simp only [sum_apply,smul_apply,ContinuousLinearMap.comp_apply,he,smul_eq_mul,Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => mul_right_comm _ _ (((g x).val - (h x).val) b a)

theorem column_smooth (hg : ContDiffOn ℝ ∞ g D) (hh : ContDiffOn ℝ ∞ h D) :
    ContDiffOn ℝ ∞ (column g h) D :=
  coordinates.contDiff.comp_contDiffOn (hg.sub hh)

theorem column_derivative (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hh : ContDiffOn ℝ ∞ h D) (hx : x ∈ D) (a : Fin 4) :
    dₐ D (column g h) a x = coordinates (jetWithin D g x a - jetWithin D h x a) := by
  have hg' := (hg.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hh' := (hh.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have he := (coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x
    (hg'.sub hh')).fderivWithin (hu _ hx)
  exact DFunLike.congr_fun he (axis a)

theorem readFirst_apply (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hh : ContDiffOn ℝ ∞ h D) (hx : x ∈ D) (a : Fin 4) :
    readFirst a (inputs D (column g h) x) = (jetWithin D g x a).val - (jetWithin D h x a).val := by
  change (coordinates.symm (dₐ D (column g h) a x)).val = _
  rw [column_derivative hu hg hh hx,coordinates.symm_apply_apply]
  rfl

/-- A scalar polynomial difference in the two first jets is the action
of a smooth linear functional on the value and derivative differences. -/
theorem polynomial_difference (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hgd : MapsTo g D regular) (hh : ContDiffOn ℝ ∞ h D) (hhd : MapsTo h D regular)
    {m n : ℕ} {f : Mat 4 → RicciCoordinates.Jet 4 → ℝ} (hf : RicciCoordinates.Bidegree m n f) :
    ∃ B : X → Inputs 10 →L[ℝ] ℝ, ContDiffOn ℝ ∞ B D ∧ ∀ x ∈ D,
      B x (inputs D (column g h) x) =
        f (g x).val⁻¹ (jetArray (jetWithin D g x)) -
        f (h x).val⁻¹ (jetArray (jetWithin D h x)) := by
  induction hf with
  | matrix i j =>
    exact ⟨_,invDiff_smooth hg hgd hh hhd i j,fun _ hx => invDiff_apply (hgd hx) (hhd hx) i j⟩
  | jet a i j =>
    refine ⟨fun _ => (entry 4 i j).comp (readFirst a),contDiffOn_const,?_⟩
    intro x hx
    rw [ContinuousLinearMap.comp_apply,readFirst_apply hu hg hh hx]
    rfl
  | scale c _ ih =>
    obtain ⟨B,hB,he⟩ := ih
    refine ⟨fun x => c • B x,(contDiffOn_const (c := c)).smul hB,?_⟩
    intro x hx
    rw [smul_apply,he x hx,smul_eq_mul,mul_sub]
  | add _ _ h₁ h₂ =>
    obtain ⟨B,hB,he⟩ := h₁
    obtain ⟨C,hC,hf⟩ := h₂
    exact ⟨_,hB.add hC,fun x hx => by rw [add_apply,he x hx,hf x hx,sub_add_sub_comm]⟩
  | sub _ _ h₁ h₂ =>
    obtain ⟨B,hB,he⟩ := h₁
    obtain ⟨C,hC,hf⟩ := h₂
    exact ⟨_,hB.sub hC,fun x hx => by rw [sub_apply,he x hx,hf x hx]; ring⟩
  | sum _ ih =>
    choose B hB he using ih
    refine ⟨_,ContDiffOn.sum (s := Finset.univ) (fun i _ => hB i),?_⟩
    intro x hx
    simp only [sum_apply,he _ x hx,Finset.sum_sub_distrib]
  | mul h₁ h₂ i₁ i₂ =>
    obtain ⟨B,hB,he⟩ := i₁
    obtain ⟨C,hC,hf⟩ := i₂
    have hc := polynomial_smooth (p := jetWithin D g) h₁ hg hgd (jetWithin_smooth hu hg)
    have hd := polynomial_smooth (p := jetWithin D h) h₂ hh hhd (jetWithin_smooth hu hh)
    refine ⟨_,(hc.smul hC).add (hd.smul hB),?_⟩
    intro x hx
    rw [add_apply,Pi.smul_apply',Pi.smul_apply',smul_apply,smul_apply,
      hf x hx,he x hx,smul_eq_mul,smul_eq_mul]
    ring

end Difference
end Curvature.Einstein.Cone
