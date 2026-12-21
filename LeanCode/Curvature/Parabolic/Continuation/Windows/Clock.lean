import Curvature.Parabolic.Continuation.Parameters
import Curvature.Parabolic.Pointwise.Basic

/-!
# Translating the time variable of a restart

For `st:fd023-1:restart-windows` retain the family of continuous
paths of all orders, now on the interval with the actual left
endpoint. The derivative formula includes the two endpoint faces.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane Label)
open Sobolev (Domain Hs)
open CurveIntegral (extend)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c T : ℝ} {hab : a < b} {ht : 0 < T} {U V : Set E}

theorem maps (c T : ℝ) : MapsTo (fun s => s-c) (Icc c (c+T)) (Icc 0 T) := by
  rintro s ⟨hl,hu⟩
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

def clock (c T : ℝ) : C(Icc c (c+T),Icc 0 T) :=
  ⟨fun s => ⟨s.val-c,maps c T s.property⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

theorem derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {v : Y} {s : ℝ} (hd : HasDerivWithinAt f v (Icc 0 T) (s-c)) :
    HasDerivWithinAt (fun t => f (t-c)) v (Icc c (c+T)) s := by
  simpa only [one_smul,Function.comp_def] using hd.scomp s
    ((hasDerivAt_id' s).sub_const c).hasDerivWithinAt (maps c T)

def slide (c : ℝ) (F : Pointwise.Family ht U) :
    Pointwise.Family (lt_add_of_pos_right c ht) U where
  open_set := F.open_set
  V i j l := (F.V i j l).comp (clock c T)
  smooth i j := (ContinuousMap.compCLM ℝ (H j) (clock c T)).contDiff.comp_contDiffOn
    (F.smooth i j)
  common i j k h l hl s := F.common i j k h l hl (clock c T s)
  deriv i j l hl s := by
    have hh := derivative (c := c) (s := s.val) (F.deriv i j l hl (clock c T s))
    refine hh.congr_of_mem ?_ s.property
    intro t ht'
    exact (CurveIntegral.extend_coe _ ((F.V i j l).comp (clock c T)) ⟨t,ht'⟩).trans
      (CurveIntegral.extend_coe _ (F.V i j l) (clock c T ⟨t,ht'⟩)).symm

theorem slide_value (F : Pointwise.Family ht U) (l : E) {s : ℝ}
    (hs : s ∈ Icc c (c+T)) (x : Plane) :
    (slide c F).value (l,s,x) = F.value (l,s-c,x) := by
  have he : (slide c F).sectionAt 0 2 l s = F.sectionAt 0 2 l (s-c) :=
    ((slide c F).sectionAt_coe 0 2 l ⟨s,hs⟩).trans
      (F.sectionAt_coe 0 2 l (clock c T ⟨s,hs⟩)).symm
  exact congrArg (fun u => Hs.realRepresentative u x) he

def restrict (F : Pointwise.Family hab U) (ho : IsOpen V) (hs : V ⊆ U) :
    Pointwise.Family hab V where
  open_set := ho
  V := F.V
  smooth i j := (F.smooth i j).mono hs
  common i j k h l hl := F.common i j k h l (hs hl)
  deriv i j l hl := F.deriv i j l (hs hl)

def path (F : Pointwise.Family hab U) {l : E} (hl : l ∈ U) : Path (Icc a b) where
  order j := F.sectionAt 0 j l
  common j t _ := F.order 0 (Nat.zero_le j) hl t
  smooth j _ _ _ h := ((Time.contDiffOn_iff_jet (r := ⊤) (uniqueDiffOn_Icc hab)).mpr
    ⟨_,F.section_jet j hl⟩).mono h

theorem at_time (F : Pointwise.Family hab U) {s : ℝ} (hs : s ∈ Icc a b) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun l => F.sectionAt 0 j l s) U := by
  have hh := (ContinuousMap.evalCLM ℝ (⟨s,hs⟩ : Icc a b)).contDiff.comp_contDiffOn (F.smooth 0 j)
  exact hh.congr fun l _ => F.sectionAt_coe 0 j l ⟨s,hs⟩

end Curvature.Parabolic.Continuation.Windows
