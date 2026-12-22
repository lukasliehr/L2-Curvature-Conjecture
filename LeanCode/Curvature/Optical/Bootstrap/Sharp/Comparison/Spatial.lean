import Curvature.Optical.Bootstrap.Sharp.Comparison.Direction
import Curvature.Optical.Massive.EnergySpace.Weak

/-!
# Recovering the weak coordinate gradient

For `st:a16-sharp:main`, change the derivative slot from the
orthonormal directions to the coordinate vectors. The weak list
derivatives in these directions are given by the energy-space
theorem. Apply the inverse frame product rule to the old slots.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (Leaf basis components components_append ListSpace Word SlabField spatialGradient)
open Heat (Profiles)
open Heat.Parameter (Time)
open Sobolev (Gradient axis)
open Massive.EnergySpace (shift shift_apply unframe Leaves)
open Resolvent (gradientWords gradientWords_apply)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q : ℕ} {z : PlaneEvent}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "D" => Planar.strip s
local notation "V" => ListSpace (0+q)
local notation "e" => A.planar.e (Prod.fst z) (Prod.snd z)

private theorem prepend (I : Word 0) (J : Word q) (i : Fin 2) :
    Fin.append I (Fin.cons i J : Word (q+1)) = Fin.cons i (Fin.append I J) := by
  funext k
  refine Fin.addCases (fun i => Fin.elim0 i) (fun j => ?_) k
  rw [Fin.append_right]
  cases j using Fin.cases with
  | zero =>
    rw [show Fin.natAdd 0 (0 : Fin (q+1)) = (0 : Fin (0+q+1)) by ext; simp,
      Fin.cons_zero,Fin.cons_zero]
  | succ j => rw [← Fin.succ_natAdd,Fin.cons_succ,Fin.cons_succ,Fin.append_right]

theorem derivative_slot (w : PlaneEvent → Gradient 2 V) (hz : z ∈ D) (i : Fin 2) :
    Tensor.insert 0 (basis i) (decode A (gradientWords (0+q) ∘ w) z) =
      inverseFrame A q z (unframe A.family w z i) := by
  apply (components e 0 q).injective
  rw [inverseFrame_apply A hz]
  apply PiLp.ext
  intro k
  obtain ⟨⟨I,J⟩,rfl⟩ := (Sharp.Frame.words 0 q).surjective k
  change components e 0 q _ (Fin.append I J) =
    (∑ j, A.family.g z (axis i) (A.family.e z.1 z.2 j) • w z j) (Fin.append I J)
  rw [components_append,Tensor.insert_first]
  have he (j : Fin 2) : (e).dualBasis j (basis i) =
      A.family.g z (axis i) (A.family.e z.1 z.2 j) := by
    rw [A.planar.dual_apply hz.1,A.metric z hz,Energy.basis_axis]
    rfl
  rw [show (∑ j, A.family.g z (axis i) (A.family.e z.1 z.2 j) • w z j) (Fin.append I J) =
      ∑ j, (A.family.g z (axis i) (A.family.e z.1 z.2 j) • w z j) (Fin.append I J) from
    map_sum (EuclideanSpace.proj (Fin.append I J) : V →L[ℝ] ℝ)
      (fun j => A.family.g z (axis i) (A.family.e z.1 z.2 j) • w z j) Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← components_append,prepend,decode,inverseFrame_apply A hz,Function.comp_apply,
    gradientWords_apply,he,PiLp.smul_apply,smul_eq_mul]

private theorem correction_eq {K L : ℝ} (P : Leaf K) (Q : Leaf L) (hg : P.P.g = Q.P.g)
    (he : P.e = Q.e) (x v : X) (c : V) :
    P.correction x v c = Q.correction x v c := by
  rcases P with ⟨⟨_,g,_,_,_⟩,a,_,_,_⟩
  rcases Q with ⟨⟨_,g',_,_,_⟩,a',_,_,_⟩
  change g = g' at hg
  change a = a' at he
  subst g' a'
  rfl

def connection (q : ℕ) (i : Fin 2) (z : PlaneEvent) :
    ListSpace (0+q) →ₗ[ℝ] ListSpace (0+q) where
  toFun c := (shift A.family (0+q)).B z c i
  map_add' u v := by rw [map_add,PiLp.add_apply]
  map_smul' a u := by rw [map_smul,PiLp.smul_apply,RingHom.id_apply]

theorem spatial_const (c : V) (i : Fin 2) (hz : z ∈ D) :
    Tensor.insert 0 (basis i) (spatialGradient (A.planar.P z.1)
      (fun x => inverseFrame A q (z.1,x) c) z.2) =
      inverseFrame A q z (-(connection A q i z c)) := by
  let t : Time s := ⟨z.1,hz.1⟩
  let L := A.planar.leaf z.1 hz.1
  let G := fun x => inverseFrame A q (z.1,x) c
  have he : L.list G = (fun _ => c) :=
    funext fun x => inverseFrame_apply A (z := (z.1,x)) (ClosedData.mem hz.1) c
  have hc : L.correction z.2 (basis i) c = connection A q i z c := by
    rw [Energy.basis_axis,correction_eq L (A.family.leaf t)
      (funext fun x => A.metric (z.1,x) (ClosedData.mem hz.1)) rfl]
    exact (shift_apply A.family _ t _ _ _).symm
  apply (components e 0 q).injective
  rw [inverseFrame_apply A hz,Sharp.Frame.spatial_insert]
  have hd := L.spatial_apply ((inverseFrame_smooth A c).slice hz.1) z.2 (basis i)
  rw [he,Leaf.derivative_apply,fderiv_const_apply,zero_apply,zero_sub,hc] at hd
  exact hd

theorem weak_space {u : PlaneEvent → V} (v : A.setting.EnergyData u) :
    Planar.WeakSpace s A.planar.P (decode A u)
      (decode A (gradientWords (0+q) ∘ v.dx)) := by
  intro i
  have hw := Massive.EnergySpace.Weak.standard (Leaves.ofFace A.massive) A.small
    v.mem v.space_mem v.space_weak i
  rw [← Energy.basis_axis i] at hw
  refine replace_target (G := decode A (fun z => unframe A.family v.dx z i)) ?_
    (fun z hz => (derivative_slot A v.dx hz i).symm)
  apply decode_direction A (connection A q i)
  · intro c
    exact replace_target (A.planar.weakSpace_classical (inverseFrame_smooth A c) i)
      (fun _ hz => spatial_const A c i hz)
  exact hw

end Curvature.Optical.Bootstrap.SharpEstimate
