import Curvature.Angular.Identity.Kernel

/-!
# The angular Hermitian form on tangent classes

Lemma 80.60 (`st:p1-sphere:identity`), sesquilinearity. The first argument is
linear, so `flip` changes the order to mathlib's convention for `IsSymm`.
-/

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Angular

variable {𝕜 : Type*} [RCLike 𝕜] {ρ c C : ℝ} {m n : Sphere × Sphere → ℝ}
  {X X' Y Y' : Sphere → Vec 𝕜}

theorem Admissible.form_add_left (hm : Admissible ρ c C m)
    (hX : MemLp X 2 σ) (hX' : MemLp X' 2 σ) (hY : MemLp Y 2 σ) :
    form (kernel 𝕜 m) (X + X') Y = form (kernel 𝕜 m) X Y + form (kernel 𝕜 m) X' Y := by
  simp only [form, Pi.add_apply, inner_add_right]
  exact integral_add (hm.integrable_kernel_inner hX hY) (hm.integrable_kernel_inner hX' hY)

theorem Admissible.form_add_right (hm : Admissible ρ c C m)
    (hX : MemLp X 2 σ) (hY : MemLp Y 2 σ) (hY' : MemLp Y' 2 σ) :
    form (kernel 𝕜 m) X (Y + Y') = form (kernel 𝕜 m) X Y + form (kernel 𝕜 m) X Y' := by
  simp only [form, Pi.add_apply, map_add, inner_add_left]
  exact integral_add (hm.integrable_kernel_inner hX hY) (hm.integrable_kernel_inner hX hY')

theorem form_smul_left (r : 𝕜) (X Y : Sphere → Vec 𝕜) :
    form (kernel 𝕜 m) (r • X) Y = r * form (kernel 𝕜 m) X Y := by
  simp only [form, Pi.smul_apply, inner_smul_right, integral_const_mul]

theorem form_smul_right (r : 𝕜) (X Y : Sphere → Vec 𝕜) :
    form (kernel 𝕜 m) X (r • Y) = conj r * form (kernel 𝕜 m) X Y := by
  simp only [form, Pi.smul_apply, map_smul, inner_smul_left, integral_const_mul]

/-- **Lemma 80.60**. The first-linear sesquilinear form on the subspace of
tangent L² classes. Addition and scaling of chosen representatives need
only agree almost everywhere with the representative of the result. -/
def Admissible.tangentForm (hm : Admissible ρ c C m) (𝕜 : Type*) [RCLike 𝕜] :
    tangentFields 𝕜 →ₗ[𝕜] tangentFields 𝕜 →ₗ⋆[𝕜] 𝕜 := by
  refine LinearMap.mk₂'ₛₗ (RingHom.id 𝕜) (starRingEnd 𝕜)
    (fun X Y => form (kernel 𝕜 m) (X : Field 𝕜) (Y : Field 𝕜)) ?_ ?_ ?_ ?_
  · intro X X' Y
    exact (form_kernel_congr (EventuallyEq.refl _ m) (Lp.coeFn_add X.val X'.val)
      .rfl).trans (hm.form_add_left (Lp.memLp _) (Lp.memLp _) (Lp.memLp _))
  · intro r X Y
    exact (form_kernel_congr (EventuallyEq.refl _ m) (Lp.coeFn_smul r X.val)
      .rfl).trans (form_smul_left r _ _)
  · intro X Y Y'
    exact (form_kernel_congr (EventuallyEq.refl _ m) .rfl
      (Lp.coeFn_add Y.val Y'.val)).trans (hm.form_add_right (Lp.memLp _) (Lp.memLp _) (Lp.memLp _))
  · intro r X Y
    exact (form_kernel_congr (EventuallyEq.refl _ m) .rfl
      (Lp.coeFn_smul r Y.val)).trans (form_smul_right r _ _)

theorem Admissible.tangentForm_apply (hm : Admissible ρ c C m) (X Y : tangentFields 𝕜) :
    hm.tangentForm 𝕜 X Y = form (kernel 𝕜 m) (X : Field 𝕜) (Y : Field 𝕜) := rfl

theorem Admissible.tangentForm_congr (hm : Admissible ρ c C m) (hn : Admissible ρ c C n)
    (he : m =ᵐ[pairMeasure] n) (𝕜 : Type*) [RCLike 𝕜] :
    hm.tangentForm 𝕜 = hn.tangentForm 𝕜 :=
  LinearMap.ext₂ fun _ _ => form_kernel_congr he .rfl .rfl

/-- The standard symmetry predicate for the conjugate-linear-first order. -/
theorem Admissible.tangentForm_isHermitian (hm : Admissible ρ c C m) (𝕜 : Type*) [RCLike 𝕜] :
    (hm.tangentForm 𝕜).flip.IsSymm :=
  ⟨fun X Y => hm.form_conj_symm Y.val X.val⟩

end Curvature.Angular
