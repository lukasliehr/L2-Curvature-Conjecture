import Curvature.Initial.Cap.Outer.Composition

/-!
# Restricting the two kinds of derivative slots

For `st:fd096-3:outer-integrals`, taking Cartesian partials of the
angular arrays means differentiating at a fixed direction and frame.
The formula also applies to the empty word in either kind of slot.
-/

open Filter Set Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Angular (Sphere Space planeAt)
open CapArea (Frame)
open Sobolev (directional axis)
open Coercivity (radial radial_unit)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pair → E} {w : Sphere}

theorem smooth_slice (hf : ContDiffOn ℝ ∞ f Ω) (w : Sphere) :
    ContDiff ℝ ∞ (fun x => f (x,w.val)) :=
  hf.comp_contDiff (contDiff_id.prodMk contDiff_const) fun x => mem x w

theorem spatial_slice_at (hf : ContDiffOn ℝ ∞ f Ω) (l : List I) (v : X) (hv : v ≠ 0) (x : X) :
    directional (l.map horizontal) f (x,v) =
      directional (l.map axis) (fun y => f (y,v)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have he := (diff hf (l.map horizontal) (show (x,v) ∈ Ω from hv)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
    have h : directional (l.map horizontal) f ∘ (fun y => (y,v)) =
        directional (l.map axis) (fun y => f (y,v)) := funext ih
    rw [h] at he
    exact DFunLike.congr_fun he.fderiv.symm (axis i)

theorem spatial_slice (hf : ContDiffOn ℝ ∞ f Ω) (l : List I) (w : Sphere) (x : X) :
    directional (l.map horizontal) f (x,w.val) =
      directional (l.map axis) (fun y => f (y,w.val)) x := by
  exact spatial_slice_at hf l w.val (ne_zero_of_mem_unit_sphere w) x

theorem angular_slice (hf : ContDiffOn ℝ ∞ f Ω) (l : List X) (x : X) :
    EqOn (fun v => directional (l.map vertical) f (x,v))
      (directional l (fun v => f (x,v))) {0}ᶜ := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro v hv
    have hh := (diff hf (l.map vertical) (z := (x,v)) hv).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)
    have he : fderiv ℝ (fun y => directional (l.map vertical) f (x,y)) v =
        fderiv ℝ (directional l (fun y => f (x,y))) v :=
      (ih.eventuallyEq_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hv)).fderiv_eq
    exact DFunLike.congr_fun (hh.fderiv.symm.trans he) i

def spaceList (l : List I) : List Dir := l.map Sum.inl
def angleList (l : List J) : List Dir := l.map Sum.inr
def angleSlot (b : Frame w) (i : J) := (b i).val

theorem spatial_test (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w) (l : List I)
    (k : List Dir) (x : X) :
    test b (spaceList l ++ k) f (x,w.val) =
      directional (l.map axis) (fun y => test b k f (y,w.val)) x := by
  rw [test,List.map_append,append,spaceList,List.map_map]
  exact spatial_slice (smooth hf _) l w x

theorem angle_test (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w) (k : List J) (x : X) :
    test b (angleList k) f (x,w.val) =
      directional (k.map (angleSlot b)) (fun v => f (x,v)) w.val := by
  rw [test,angleList,List.map_map]
  have h := angular_slice hf (k.map (angleSlot b)) x
    (show w.val ∈ ({0} : Set X)ᶜ from ne_zero_of_mem_unit_sphere w)
  rw [List.map_map] at h
  exact h

theorem test_perm (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w) {l k : List Dir} (h : l.Perm k)
    (x : X) : test b l f (x,w.val) = test b k f (x,w.val) :=
  perm hf (h.map _) (mem x w)

theorem separate (l : List Dir) : ∃ s : List I, ∃ t : List J,
    l.Perm (spaceList s ++ angleList t) ∧ s.length + t.length = l.length := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,rfl⟩
  | cons a l ih =>
    obtain ⟨s,t,he,hl⟩ := ih
    cases a with
    | inl i => exact ⟨i::s,t,he.cons _,by simp; omega⟩
    | inr i => exact ⟨s,i::t,(he.cons _).trans List.perm_middle.symm,by simp; omega⟩

theorem directional_zero (l : List X) (v : E) (x : X) (hl : l ≠ []) :
    directional l (fun _ => v) x = 0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons i l =>
    have hc (k : List X) : ∃ a : E, directional k (fun _ => v) = fun _ => a := by
      induction k with
      | nil => exact ⟨v,rfl⟩
      | cons j k ih =>
        obtain ⟨a,ha⟩ := ih
        exact ⟨0,by simp [directional,ha]⟩
    obtain ⟨a,ha⟩ := hc l
    simp [directional,ha]

theorem constant_spatial {g : X → E} (hg : ContDiffOn ℝ ∞ (fun z : Pair => g z.2) Ω)
    (b : Frame w) (i : I) (l : List Dir) (x : X) :
    test b (.inl i :: l) (fun z => g z.2) (x,w.val) = 0 := by
  obtain ⟨s,t,he,_⟩ := separate l
  rw [test_perm hg b (he.cons (.inl i)) x]
  change test b (spaceList (i::s) ++ angleList t) _ _ = _
  rw [spatial_test hg]
  simp_rw [angle_test hg]
  exact directional_zero _ _ _ (by simp)

end Curvature.Initial.Cap.Outer
