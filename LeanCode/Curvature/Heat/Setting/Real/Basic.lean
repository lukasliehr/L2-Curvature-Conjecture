import Curvature.Heat.Resolvent

/-!
# Real forms of the complex spaces

For `st:heat-b:setting`, retain the two involutions on the
complex spaces. Orthogonal projection to their fixed spaces
commutes with the inclusion. Resolvent uniqueness on the full
complex space then gives invariance of the real space.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


structure Conjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  J : H →ₗᵢ[ℝ] H
  involutive : Function.Involutive J
  inner : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ

namespace Conjugation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : Conjugation H)

@[simp] theorem apply_apply (x : H) : C.J (C.J x) = x := C.involutive x

def fixed : Submodule ℝ H where
  carrier := {x | C.J x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := (map_add C.J x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r x hx := (map_smul C.J r x).trans (congrArg (r • ·) hx)

theorem mem_fixed {x : H} : x ∈ C.fixed ↔ C.J x = x := Iff.rfl

@[simp] theorem fixed_apply (x : C.fixed) : C.J x = x := x.property

theorem closed : IsClosed (C.fixed : Set H) := isClosed_eq C.J.continuous continuous_id

instance [CompleteSpace H] : CompleteSpace C.fixed := C.closed.completeSpace_coe

def realPart : H →L[ℝ] H :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ H + C.J.toContinuousLinearMap)

theorem realPart_apply (x : H) : C.realPart x = (1/2:ℝ) • (x + C.J x) := rfl

theorem realPart_add (x y : H) : C.realPart (x + y) = C.realPart x + C.realPart y := map_add ..

theorem realPart_mem (x : H) : C.realPart x ∈ C.fixed := by
  rw [C.mem_fixed,C.realPart_apply,map_smul,map_add,C.apply_apply,add_comm]

theorem realPart_fixed {x : H} (hx : x ∈ C.fixed) : C.realPart x = x := by
  rw [C.realPart_apply,C.mem_fixed.mp hx,← two_smul ℝ x,smul_smul]
  norm_num

theorem norm_realPart_le (x : H) : ‖C.realPart x‖ ≤ ‖x‖ := by
  rw [C.realPart_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have he := norm_add_le x (C.J x)
  rw [C.J.norm_map] at he
  linarith

theorem fixed_inner (x y : C.fixed) : ⟪(x : H),(y : H)⟫_ℂ = ↑⟪x,y⟫_ℝ := by
  have hh := C.inner x y
  rw [C.fixed_apply,C.fixed_apply] at hh
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.mp hh.symm

def project : H →L[ℝ] C.fixed := C.realPart.codRestrict C.fixed C.realPart_mem

@[simp] theorem project_apply (x : H) : (C.project x : H) = C.realPart x := rfl

theorem dense_project {ι : Type*} {w : ι → H} (h : DenseRange w) :
    DenseRange (C.project ∘ w) :=
  (show DenseRange C.project from Function.Surjective.denseRange fun x =>
    ⟨x,Subtype.ext (C.realPart_fixed x.property)⟩).comp h C.project.continuous

end Conjugation

namespace ClosedForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

structure Conjugation (F : ClosedForm H V) where
  ambient : Heat.Conjugation H
  form : Heat.Conjugation V
  commutes : ∀ x, ambient.J (F.iota x) = F.iota (form.J x)

namespace Conjugation
variable {F : ClosedForm H V} (A : Conjugation F)

theorem realPart_iota (v : V) :
    A.ambient.realPart (F.iota v) = F.iota (A.form.realPart v) := by
  change _ = (F.iota.restrictScalars ℝ) _
  rw [Heat.Conjugation.realPart_apply,Heat.Conjugation.realPart_apply,map_smul,map_add,
    A.commutes]
  rfl

def iota : A.form.fixed →L[ℝ] A.ambient.fixed :=
  ((F.iota.restrictScalars ℝ).comp A.form.fixed.subtypeL).codRestrict A.ambient.fixed fun v => by
    change A.ambient.J (F.iota v) = F.iota v
    rw [A.commutes,A.form.fixed_apply]

@[simp] theorem iota_apply (v : A.form.fixed) : (A.iota v : H) = F.iota v := rfl

theorem iota_injective : Function.Injective A.iota :=
  fun _ _ he => Subtype.ext (F.injective (congrArg Subtype.val he))

theorem iota_dense : DenseRange A.iota := by
  apply (A.ambient.dense_project F.dense).mono
  rintro _ ⟨v,rfl⟩
  exact ⟨A.form.project v,Subtype.ext (A.realPart_iota v).symm⟩

theorem diagonalV (x : H) :
    A.form.J (F.resolventV x) = F.resolventV (A.ambient.J x) := by
  apply ext_inner_left ℂ
  intro w
  obtain ⟨v,rfl⟩ := A.form.involutive.surjective w
  rw [A.form.inner,F.inner_resolventV,F.inner_resolventV,← A.commutes,A.ambient.inner]

theorem diagonal (x : H) :
    A.ambient.J (F.resolvent x) = F.resolvent (A.ambient.J x) := by
  rw [F.resolvent_apply,A.commutes,A.diagonalV,F.resolvent_apply]

def resolvent : A.ambient.fixed →L[ℝ] A.ambient.fixed :=
  ((F.resolvent.restrictScalars ℝ).comp A.ambient.fixed.subtypeL).codRestrict A.ambient.fixed
    fun x => by
      change A.ambient.J (F.resolvent x) = F.resolvent x
      rw [A.diagonal,A.ambient.fixed_apply]

@[simp] theorem resolvent_apply (x : A.ambient.fixed) : (A.resolvent x : H) = F.resolvent x := rfl

theorem resolvent_injective : Function.Injective A.resolvent :=
  fun _ _ he => Subtype.ext (F.resolvent_injective (congrArg Subtype.val he))

end Conjugation
end ClosedForm
end Curvature.Heat
