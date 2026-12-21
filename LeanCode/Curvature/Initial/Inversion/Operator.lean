import Curvature.Initial.Inversion.Spaces
import Curvature.Initial.Inversion.Annulus.Basic
import Curvature.FIO.Homogeneous.Onto

/-!
# The two rows and their square-integrable realization

Definition 67.1 (`st:initial-inversion:setting`). Keep the
pointwise second row until its square integrability has been
established. Taking the class is linear on the subspace where
this is possible. The first row uses the homogeneous isometry
on exactly the position class constructed from the input.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.Inversion
open FIO (Scalar)
open FIO.Homogeneous (Dot First includeH1 includeH1_value)
open Sobolev (Hs L2Class Domain)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open FIO.Homogeneous (absolute absolute_H1)

def smoothSpace : Submodule ℂ (Domain 3 → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Domain 3 => (0:ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    exact (contDiff_const (c := c)).smul hf

namespace Rows

variable {B : Type*} [AddCommGroup B] [Module ℂ B]

def first (v : B →ₗ[ℂ] First) : B →ₗ[ℂ] Scalar :=
  absolute.toLinearEquiv.toLinearMap.comp (Classes.energy.comp v)

theorem frequency (v : B →ₗ[ℂ] First) (h : B) :
    ⇑(FIO.frequency (first v h)) =ᵐ[volume]
      fun ξ => ‖ξ‖ • FIO.frequency (Hs.physical zero_le_one (v h)) ξ :=
  absolute_H1 _

theorem norm (v : B →ₗ[ℂ] First) (h : B) :
    ‖first v h‖ = ‖(Classes.energy (v h)).gradient‖ :=
  absolute.norm_map _

def data (v : B →ₗ[ℂ] First) (q : B →ₗ[ℂ] smoothSpace) :
    B →ₗ[ℂ] (Scalar × smoothSpace) := (first v).prod q

variable (q : B →ₗ[ℂ] smoothSpace)

def domain : Submodule ℂ B where
  carrier := {h | MemLp (q h).val 2 volume}
  zero_mem' := by rw [Set.mem_setOf_eq,map_zero]; exact MemLp.zero
  add_mem' := by
    intro x y hx hy
    change MemLp (q (x+y)).val 2 volume
    rw [map_add]
    exact MemLp.add hx hy
  smul_mem' := by
    intro c x hx
    change MemLp (q (c • x)).val 2 volume
    rw [map_smul]
    exact MemLp.const_smul hx c

theorem mem_domain (x : B) : x ∈ domain q ↔ MemLp (q x).val 2 volume := Iff.rfl

def second : domain q →ₗ[ℂ] Scalar where
  toFun x := ((mem_domain q x.val).mp x.property).toLp _
  map_add' x y := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [Submodule.coe_add,map_add]
    exact ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm).trans
      (Lp.coeFn_add _ _).symm
  map_smul' c x := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [Submodule.coe_smul,map_smul,RingHom.id_apply]
    exact ((MemLp.coeFn_toLp _).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm

theorem second_ae (x : domain q) : ⇑(second q x) =ᵐ[volume] (q x.val).val :=
  ((mem_domain q x.val).mp x.property).coeFn_toLp

def realize (v : B →ₗ[ℂ] First) : domain q →ₗ[ℂ] Y₀ where
  toFun x := WithLp.toLp 2 ![first v x.val,second q x]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_add (first v) x.val y.val
    · exact map_add (second q) x y
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_smul (first v) c x.val
    · exact map_smul (second q) c x

theorem realize_eq (v : B →ₗ[ℂ] First) (h : domain q) :
    realize q v h 0 = (data v q h.val).1 ∧
    ⇑(realize q v h 1) =ᵐ[volume] (data v q h.val).2.val :=
  ⟨rfl,second_ae q h⟩

end Rows
end Curvature.Initial.Inversion
