import Curvature.Parabolic.GraphSetting.Spatial
import Curvature.Sobolev.Directional

/-!
# Ordered mixed derivatives on the open equation domain

For `st:fd023-1:local-mixed`, a time derivative has weight two
and each spatial letter weight one. Products may be differentiated
in the original order. Permutations are used only on the open
neighbourhood of the closed cylinder.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
open Graph (Label Plane)
open Sobolev (axis directional)

abbrev Letter := Option (Fin 2)
abbrev Word := List Letter

def direction : Letter → Label
  | none => (1,0)
  | some i => (0,axis i)

def clocks (l : Word) := l.count none

def order (l : Word) := l.length + clocks l

def spatial (l : List (Fin 2)) : Word := l.map some

@[simp] theorem clocks_nil : clocks [] = 0 := rfl
@[simp] theorem clocks_cons (i : Fin 2) (l : Word) : clocks (some i :: l) = clocks l := by
  simp [clocks]
@[simp] theorem clocks_time (l : Word) : clocks (none :: l) = clocks l + 1 := by
  simp [clocks]
@[simp] theorem clocks_append (l k : Word) : clocks (l++k) = clocks l + clocks k :=
  List.count_append
@[simp] theorem length_spatial (l : List (Fin 2)) : (spatial l).length = l.length := List.length_map _
@[simp] theorem clocks_spatial (l : List (Fin 2)) : clocks (spatial l) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (clocks_cons i (spatial l)).trans ih

theorem spatial_iff (l : Word) (h : clocks l = 0) : ∃ k, l = spatial k := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    cases i with
    | none => simp at h
    | some i =>
      obtain ⟨k,rfl⟩ := ih ((clocks_cons i l).symm.trans h)
      exact ⟨i::k,rfl⟩

theorem time_iff {l : Word} (h : clocks l ≠ 0) : ∃ k, l.Perm (none :: k) ∧
    clocks l = clocks k + 1 ∧ l.length = k.length + 1 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    cases i with
    | none => exact ⟨l,List.Perm.refl _,clocks_time _,rfl⟩
    | some i =>
      obtain ⟨k,hp,hk,hl⟩ := ih (by rwa [clocks_cons] at h)
      exact ⟨some i :: k,(hp.cons _).trans (List.Perm.swap _ _ _),
        by simp [hk],by simp [hl]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Label} {x : Label}

def jet (l : Word) (f : Label → E) := directional (l.map direction) f

@[simp] theorem jet_nil (f : Label → E) : jet [] f = f := rfl

theorem jet_cons (v : Letter) (l : Word) (f : Label → E) :
    jet (v::l) f = fun y => fderiv ℝ (jet l f) y (direction v) := rfl

theorem jet_append (l k : Word) (f : Label → E) :
    jet (l++k) f = jet l (jet k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,jet_cons,jet_cons,ih]

theorem smooth {f : Label → E} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (l : Word) :
    ContDiffOn ℝ ∞ (jet l f) Ω := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem diff {f : Label → E} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (l : Word)
    (hx : x ∈ Ω) : DifferentiableAt ℝ (jet l f) x :=
  ((smooth ho hf l).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

theorem perm {f : Label → E} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {l k : Word} (hp : l.Perm k) : EqOn (jet l f) (jet k f) Ω :=
  Sobolev.directional_perm ho
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (l.map direction).length))
    le_rfl (hp.map direction)

theorem commute {f : Label → E} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (l k : Word) (hx : x ∈ Ω) : jet l (jet k f) x = jet k (jet l f) x := by
  rw [← jet_append,← jet_append]
  exact perm ho hf List.perm_append_comm hx

theorem congr {f g : Label → E} (ho : IsOpen Ω) (he : EqOn f g Ω) (l : Word) :
    EqOn (jet l f) (jet l g) Ω := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro x hx
    exact DFunLike.congr_fun ((ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)) (direction i)

theorem add {f g : Label → E} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (l : Word) :
    EqOn (jet l (fun x => f x + g x)) (fun x => jet l f x + jet l g x) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    change fderiv ℝ (jet l _) x (direction i) = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,
      fderiv_fun_add (diff ho hf l hx) (diff ho hg l hx)]
    rfl

theorem sum {ι : Type*} [Fintype ι] (f : ι → Label → E) (ho : IsOpen Ω)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (l : Word) :
    EqOn (jet l (fun x => ∑ i, f i x)) (fun x => ∑ i, jet l (f i) x) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    change fderiv ℝ (jet l _) x (direction i) = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,
      fderiv_fun_sum (fun j _ => diff ho (hf j) l hx),sum_apply]
    rfl

end Curvature.Parabolic.Interior.Mixed
