import Curvature.Heat.Setting.Real.Generator
import Curvature.Heat.Setting.Symbols.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Restricting the real-symbol calculus

For `st:heat-b:setting`, the closed condition of commuting with
conjugation holds on constants and the coordinate, hence on all
continuous symbols by the real Stone–Weierstrass theorem.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


namespace ClosedForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def op (F : ClosedForm H V) : Symbol →ₐ[ℝ] (H →L[ℂ] H) :=
  F.resolvent_positiveContraction.calculus.toAlgHom

theorem op_apply (F : ClosedForm H V) (g : Symbol) :
    F.op g = F.resolvent_positiveContraction.calculus g := rfl

@[simp] theorem op_coord (F : ClosedForm H V) : F.op coord = F.resolvent :=
  F.resolvent_positiveContraction.calculus_coord

theorem op_continuous (F : ClosedForm H V) : Continuous F.op :=
  F.resolvent_positiveContraction.calculusCLM.continuous

namespace Conjugation
variable {F : ClosedForm H V} (A : Conjugation F)

theorem op_comm (g : Symbol) :
    ∀ x : H, A.ambient.J (F.op g x) = F.op g (A.ambient.J x) := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x
    have hc : ContinuousMap.const Y r = r • (1 : Symbol) := by ext; simp
    rw [hc,map_smul,map_one]
    change A.ambient.J (r • x) = r • A.ambient.J x
    exact map_smul ..
  | id =>
    change ∀ x, A.ambient.J (F.op coord x) = F.op coord (A.ambient.J x)
    rw [F.op_coord]
    exact A.diagonal
  | star_id =>
    have he : star coord = coord := by ext; simp
    change ∀ x, A.ambient.J (F.op (star coord) x) = F.op (star coord) (A.ambient.J x)
    rw [he,F.op_coord]
    exact A.diagonal
  | add g h hg hh =>
    intro x
    rw [map_add,add_apply,add_apply,map_add,hg,hh]
  | mul g h hg hh =>
    intro x
    rw [map_mul]
    change A.ambient.J (F.op g (F.op h x)) = F.op g (F.op h (A.ambient.J x))
    rw [hg,hh]
  | frequently g hg =>
    intro x
    have hc (z : H) : Continuous fun f : Symbol => F.op f z :=
      F.op_continuous.clm_apply continuous_const
    have h := isClosed_eq (A.ambient.J.continuous.comp (hc x)) (hc (A.ambient.J x))
    exact h.mem_of_frequently_of_tendsto (hg.mono fun _ hy => hy x) tendsto_id

theorem calculus_comm (g : C(Y,ℝ)) (x : H) :
    A.ambient.J (F.resolvent_positiveContraction.calculus g x) =
      F.resolvent_positiveContraction.calculus g (A.ambient.J x) := A.op_comm g x

def restriction (g : Symbol) : A.ambient.fixed →L[ℝ] A.ambient.fixed :=
  (((F.op g).restrictScalars ℝ).comp A.ambient.fixed.subtypeL).codRestrict A.ambient.fixed
    fun x => by
      change A.ambient.J (F.op g x) = F.op g x
      rw [A.op_comm,A.ambient.fixed_apply]

def op : Symbol →ₐ[ℝ] (A.ambient.fixed →L[ℝ] A.ambient.fixed) where
  toFun := A.restriction
  map_zero' := by
    ext x
    change F.op 0 x = 0
    rw [map_zero,zero_apply]
  map_one' := by
    ext x
    change F.op 1 x = x
    rw [map_one]
    rfl
  map_add' g h := by
    ext x
    change F.op (g+h) x = F.op g x + F.op h x
    rw [map_add,add_apply]
  map_mul' g h := by
    ext x
    change F.op (g*h) x = F.op g (F.op h x)
    rw [map_mul]
    rfl
  commutes' r := by
    ext x
    change F.op (algebraMap ℝ Symbol r) x = r • (x : H)
    rw [F.op.commutes]
    rfl

@[simp] theorem op_apply (g : Symbol) (x : A.ambient.fixed) :
    (A.op g x : H) = F.op g x := rfl

@[simp] theorem op_coord : A.op coord = A.resolvent := by
  ext x
  rw [A.op_apply,A.resolvent_apply,F.op_coord]

end Conjugation
end ClosedForm
end Curvature.Heat
