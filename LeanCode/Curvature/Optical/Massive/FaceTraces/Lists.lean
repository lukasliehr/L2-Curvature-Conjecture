import Curvature.Optical.Massive.FaceTraces.Energy
import Curvature.Optical.Massive.Data.Symmetric

/-!
# Ambient tensor orders for the two block energies

The first block has two scalar slots and a covector. The second
has a full two-tensor and a covector with the parallel trace-free
projection on the first summand. In both cases each complex entry
occupies two positions in the real component list.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Lists

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace Word)
open Split (Target)
open Besov (Lists₁ Lists₂ entries₁ entries₂)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {K : ℝ} (L : Leaf K)

abbrev I₁ := (Fin 2 × Fin 2) ⊕ Fin 2
abbrev I₂ := Fin 2 ⊕ Fin 2

def q₁ : I₁ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def q₂ : I₂ → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
abbrev A₁ := Ambient (fun _ => 0) q₁
abbrev A₂ := Ambient (fun _ => 0) q₂

def covector (v : Target (Fin 2)) (i : Fin 2) : ListSpace 1 :=
  WithLp.toLp 2 fun w => v (w 0,i)

theorem covector_sq (v : Target (Fin 2)) :
    (∑ i, ‖covector v i‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ v,Fintype.sum_prod_type,Finset.sum_comm (f := fun i j =>
    ‖v (i,j)‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun _ => rfl

def pack₁ (u : Lists₁) : A₁ :=
  WithLp.toLp 2 fun
    | .inl i => (WithLp.toLp 2 (fun _ : Word 0 => u.ofLp.1 i) : ListSpace 0)
    | .inr i => covector u.ofLp.2 i

def pack₂ (u : Lists₂) : A₂ :=
  WithLp.toLp 2 fun
    | .inl i => (WithLp.toLp 2 (fun w : Word 2 => u.ofLp.1 (w,i)) : ListSpace 2)
    | .inr i => covector u.ofLp.2 i

theorem pack₁_sq (u : Lists₁) : ‖pack₁ u‖^2 = ‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type,WithLp.prod_norm_sq_eq_of_L2]
  refine congrArg₂ (· + ·) ?_ (covector_sq u.ofLp.2)
  change _ = ‖u.ofLp.1‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(WithLp.toLp 2 (fun _ : Word 0 => u.ofLp.1 i) : ListSpace 0)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]

theorem pack₂_sq (u : Lists₂) : ‖pack₂ u‖^2 = ‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type,WithLp.prod_norm_sq_eq_of_L2]
  refine congrArg₂ (· + ·) ?_ (covector_sq u.ofLp.2)
  change _ = ‖u.ofLp.1‖^2
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Finset.sum_comm (f := fun i j =>
    ‖u.ofLp.1 (i,j)‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(WithLp.toLp 2 (fun w : Word 2 => u.ofLp.1 (w,i)) : ListSpace 2)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2]

def map₁ : Lists₁ →ₗᵢ[ℝ] A₁ where
  toFun := pack₁
  map_add' u v := by
    apply PiLp.ext
    rintro (i|i) <;> rfl
  map_smul' c u := by
    apply PiLp.ext
    rintro (i|i) <;> rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (pack₁_sq u)

def map₂ : Lists₂ →ₗᵢ[ℝ] A₂ where
  toFun := pack₂
  map_add' u v := by
    apply PiLp.ext
    rintro (i|i) <;> rfl
  map_smul' c u := by
    apply PiLp.ext
    rintro (i|i) <;> rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (pack₂_sq u)

def incl₁ : W₁ →ₗᵢ[ℝ] A₁ := map₁.comp entries₁
def incl₂ : W₂ →ₗᵢ[ℝ] A₂ := map₂.comp entries₂

def proj₁ := Projection.full L (fun _ => 0) q₁

def select : ∀ i : I₂, ListSpace (0 + q₂ i) →L[ℝ] ListSpace (0 + q₂ i)
  | .inl _ => stfProject ℝ
  | .inr _ => ContinuousLinearMap.id ℝ _

def projMap : A₂ →L[ℝ] A₂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => select i (u i)
    map_add' u v := PiLp.ext fun i => map_add (select i) (u i) (v i)
    map_smul' c v := PiLp.ext fun i => map_smul (select i) c (v i) }

def proj₂ : Projection L (fun _ => 0) q₂ where
  P _ := projMap
  smooth := contDiff_const
  idem _ u := by
    apply PiLp.ext
    rintro (i|i)
    · exact stfProject_idem ℝ (u (.inl i))
    · rfl
  symm _ u v := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    rintro (i|i) _
    · exact stfProject_symm ℝ (u (.inl i)) (v (.inl i))
    · rfl
  parallel u hu x v := by
    apply PiLp.ext
    rintro (i|i)
    · exact stf_derivative L ((contDiff_piLp 2).mp hu (.inl i)) x v
    · rfl

theorem proj₂_fixed (x : X) (w : W₂) : (proj₂ L).P x (incl₂ w) = incl₂ w := by
  apply PiLp.ext
  rintro (i|i)
  · apply stfProject_fixed ℝ
    refine ⟨fun j k => ?_,?_⟩
    · exact congrArg (Split.piece i) (w.ofLp.1.property.1 j k)
    · exact (map_sum (Split.piece i) (fun j => w.ofLp.1.val ![j,j]) Finset.univ).symm.trans
        ((congrArg (Split.piece i) w.ofLp.1.property.2).trans (map_zero _))
  · rfl

theorem incl₁_onto (u : A₁) : u ∈ Set.range incl₁ := by
  let a : ScalarPair := WithLp.toLp 2 fun i =>
    (⟨u (.inl (i,0)) Fin.elim0,u (.inl (i,1)) Fin.elim0⟩ : ℂ)
  let d : Covector := WithLp.toLp 2 fun i =>
    (⟨u (.inr 0) ![i],u (.inr 1) ![i]⟩ : ℂ)
  refine ⟨WithLp.toLp 2 (a,d),?_⟩
  apply PiLp.ext
  rintro (⟨j,i⟩|i)
  · apply PiLp.ext
    intro w
    change Word 0 at w
    have hh : w = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
    rw [hh]
    fin_cases i <;> rfl
  · apply PiLp.ext
    intro w
    change Word 1 at w
    have hh : w = ![w 0] := by funext k; fin_cases k; rfl
    rw [hh]
    fin_cases i <;> rfl

theorem incl₂_onto (x : X) (u : A₂) (hu : (proj₂ L).P x u = u) : u ∈ Set.range incl₂ := by
  have hs (i : Fin 2) : u (.inl i) ∈ stf ℝ := by
    rw [← hu]
    exact stfProject_mem ℝ (u (.inl i))
  let a : Hodge.Components ℂ 2 :=
    WithLp.toLp 2 fun w => (⟨u (.inl 0) w,u (.inl 1) w⟩ : ℂ)
  have ha : a ∈ stf ℂ := by
    refine ⟨fun i j => Complex.ext ((hs 0).1 i j) ((hs 1).1 i j),?_⟩
    apply Complex.ext
    · rw [Complex.re_sum]; exact (hs 0).2
    · rw [Complex.im_sum]; exact (hs 1).2
  let d : Covector := WithLp.toLp 2 fun i =>
    (⟨u (.inr 0) ![i],u (.inr 1) ![i]⟩ : ℂ)
  refine ⟨WithLp.toLp 2 ((⟨a,ha⟩ : stf ℂ),d),?_⟩
  apply PiLp.ext
  rintro (i|i)
  · fin_cases i <;> rfl
  · apply PiLp.ext
    intro w
    change Word 1 at w
    have hh : w = ![w 0] := by funext k; fin_cases k; rfl
    rw [hh]
    fin_cases i <;> rfl

end Curvature.Optical.Massive.FaceTraces.Lists
