import Curvature.Initial.CauchyRows.Core

/-!
# Cauchy data on the annular core and the two row bounds

Definition `st:fd091-1:rows` at arbitrary affine radius. The second
component of the core map is a smooth function. Its L² class is
taken only after invoking the row realization.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows
open Angular (Space)
open Parabolic.Graph (Field)
open FIO (Scalar H G H₁ X₁)
open FIO.Weights (base)
open Inversion (Inputs Data Seed values derivatives initial position physicalRow)
open Optical.NormalData (plus minus)
open Sobolev (Hs)

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} (D : Data g gbar u R₀)

def cauchy : Inputs →ₗ[ℂ] ((Space → ℂ) × (Space → ℂ)) :=
  ((position D).prod ((-Complex.I) • physicalRow D)).comp FIO.Weights.scale.toLinearMap

theorem cauchy_eq (f : Inputs) : cauchy D f =
    (position D (FIO.Weights.scale f),(-Complex.I) • physicalRow D (FIO.Weights.scale f)) := rfl

theorem position_eq (f : Inputs) :
    (cauchy D f).1 = Inversion.M D plus f.1 + Inversion.M D minus f.2 := by
  have hh (σ) (x : Inversion.Dstar) :
      Inversion.M D σ (Inversion.radius.symm (Inversion.radius x)) = Inversion.M D σ x :=
    congrArg (Inversion.M D σ) (Inversion.radius.symm_apply_apply x)
  exact congrArg₂ (· + ·) (hh plus f.1) (hh minus f.2)

theorem velocity_eq (f : Inputs) :
    (cauchy D f).2 = (-Complex.I) •
      (Inversion.Q D plus (Inversion.radius f.1) - Inversion.Q D minus (Inversion.radius f.2)) :=
  rfl

theorem cauchy_smooth (f : Inputs) :
    ContDiff ℝ ∞ (cauchy D f).1 ∧ ContDiff ℝ ∞ (cauchy D f).2 :=
  ⟨Inversion.position_smooth D _,(Inversion.row_smooth D (FIO.Weights.scale f)).const_smul (-Complex.I)⟩

theorem position_mem (f : Inputs) :
    (∃ v : FIO.Homogeneous.First, ⇑(Hs.physical zero_le_one v) =ᵐ[volume] (cauchy D f).1) ∧
      MemLp (cauchy D f).1 6 volume :=
  ⟨Inversion.position_one D _,(Inversion.position_energy D _).2⟩

structure Rows (B : ℝ) where
  one : 1 ≤ B
  A : H ≃L[ℂ] G
  A₁ : X₁ ≃L[ℂ] H₁
  compatible : ∀ x, values (A₁ x) = A (FIO.value x)
  realizes : ∀ h : Inputs, A (base h) 0 = (initial D h).1 ∧
    ⇑(A (base h) 1) =ᵐ[volume] (initial D h).2.val
  forward : ∀ x, ‖A x‖ ≤ B * ‖x‖
  inverse : ∀ y, ‖A.symm y‖ ≤ B * ‖y‖
  forward_first : ∀ x, ‖derivatives (A₁ x)‖ ≤ B * ‖FIO.radius x‖
  inverse_first : ∀ y, ‖FIO.radius (A₁.symm y)‖ ≤ B * ‖derivatives y‖

namespace Rows
variable {D} (a : Rows D B)

theorem inverse_compatible (y : H₁) : FIO.value (a.A₁.symm y) = a.A.symm (values y) := by
  apply a.A.injective
  rw [← a.compatible,a.A₁.apply_symm_apply,a.A.apply_symm_apply]

theorem first_iff (h : H) : a.A h ∈ Set.range values ↔ h ∈ Set.range FIO.value := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨a.A₁.symm y,by rw [a.inverse_compatible,hy,a.A.symm_apply_apply]⟩
  rintro ⟨x,rfl⟩
  exact ⟨a.A₁ x,a.compatible x⟩

theorem bijOn : Set.BijOn a.A (Set.range FIO.value) (Set.range values) := by
  refine ⟨fun h hh => (a.first_iff h).mpr hh,a.A.injective.injOn,?_⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨FIO.value (a.A₁.symm y),mem_range_self _,by rw [a.inverse_compatible,a.A.apply_symm_apply]⟩

include a in
theorem mem_domain (h : Inputs) : h ∈ Inversion.domain D :=
  (Lp.memLp (a.A (base h) 1)).ae_eq (a.realizes h).2

include a in
theorem domain_top : Inversion.domain D = ⊤ := top_unique fun h _ => a.mem_domain h

theorem data_eq (h : Inversion.domain D) : a.A (base h.val) = Inversion.dataMap D h := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (a.realizes h.val).1.trans (Inversion.dataMap_eq D h).1.symm
  exact Lp.ext ((a.realizes h.val).2.trans (Inversion.dataMap_eq D h).2.symm)

theorem velocity_class (f : Inputs) :
    ⇑((-Complex.I) • a.A (scale (annular f)) 1 : Scalar) =ᵐ[volume] (cauchy D f).2 := by
  rw [scale_annular]
  exact (Lp.coeFn_smul _ _).trans ((a.realizes _).2.const_smul _)

theorem position_class (f : Inputs) :
    ⇑(FIO.Homogeneous.absolute.symm (a.A (scale (annular f)) 0)).value =ᵐ[volume]
      (cauchy D f).1 := by
  rw [scale_annular,(a.realizes _).1,(Inversion.initial_formula D _).1,
    FIO.Homogeneous.absolute.symm_apply_apply]
  exact (Inversion.position_energy D _).1

end Rows
end Curvature.Initial.CauchyRows
