import Curvature.Initial.Continuity.Parameters.Fields
import Curvature.Initial.Continuity.Parameters.Fourier
import Curvature.Initial.Local.Maximal.Union
import Curvature.Parabolic.Continuation.Parameters.Join

/-!
# Identification on a longer closed interval

For Lemma 53.31, strict bounds on the joined solutions give
admissible endpoints for the original maximality problem.
Uniqueness therefore identifies the extension with the same
incoming maximal graphs on a slightly shorter closed interval.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters
open Parabolic
open Parabolic.Graph (Field Label Plane)
open Parabolic.Continuation
open Curvature.Parabolic.Pointwise (Point strip)
open Local (rotate)
open Curvature.Parabolic.Continuation.Parameters.Join (region)

variable {U V K : Set Plane} {b c t : ℝ} {S : WithTop ℝ} {g k : Field} {l : Plane}
    {r : Site → ℝ}

theorem incoming_mono (h : Weighted.Incoming (-2) b 1 U r)
    (ho : IsOpen V) (hs : V ⊆ U) (hc : -2 < c) (hcb : c ≤ b) :
    Weighted.Incoming (-2) c 1 V r := by
  have hm : strip (-2) c V ⊆ strip (-2) b U :=
    prod_mono hs (prod_mono (Icc_subset_Icc_right hcb) Subset.rfl)
  refine ⟨hc,ho,h.smooth.mono hm,?_,fun l hl => h.zero l (hs hl),?_⟩
  · intro K hk hK n v
    obtain ⟨C,hC,hc'⟩ := h.bounded K hk (hK.trans hs) n v
    refine ⟨C,hC,fun x hx => ?_⟩
    have hu : x ∈ strip (-2) c V := ⟨hK hx.1,hx.2⟩
    rw [iteratedFDerivWithin_subset hm (Decay.unique hc ho) (Decay.unique h.lt h.open_set)
      (h.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) hu]
    exact hc' _ ⟨hx.1,Icc_subset_Icc_right hcb hx.2.1,hx.2.2⟩
  · intro l hl
    obtain ⟨g,k,lo,hi,hd,u,hu⟩ := h.solution l (hs hl)
    let v : ClosedSolution g k (-2) c :=
      ⟨hc.le,u.δ,u.positive,Local.Maximal.«prefix» u.extension
        (hc.trans (lt_add_of_pos_right _ u.positive)) (WithTop.coe_le_coe.mpr (by linarith))⟩
    exact ⟨g,k,lo,hi,hd,v,fun w hw => hu ⟨Icc_subset_Icc_right hcb hw.1,hw.2⟩⟩

namespace Family
variable (F : Family)

theorem identify (h : Weighted.Incoming (-2) b 1 U r)
    (hU : U ⊆ F.Λ) (hb : 2 < b) (he : EqOn r F.value (strip (-2) 2 U))
    (hl : l ∈ U) (hc : 2 < c) (hcb : c < b)
    (hg : ∀ s ∈ Icc 2 c, ∀ y, good (strip (-2) b U) r (l,s,y))
    (v : ClosedSolution (rotate (F.Q l) F.g) (rotate (F.Q l) F.k) (-2) b)
    (hv : (fun w => r (l,w)) = v.r) :
    (c : WithTop ℝ) ≤ F.S l ∧
      ∀ s ∈ Ico (-2) c, ∀ y, F.value (l,s,y) = r (l,s,y) := by
  have hL := hU hl
  have h₀ (y) : v.f (-2,y) = -2 + 0 :=
    congrArg ((-2:ℝ) + ·) ((congrFun hv (-2,y)).symm.trans (h.zero l hl y))
  have hi : ∀ t ∈ Ico (-2) c, ∀ y,
      ‖Graph.slope v.f (t,y)‖ < ε₀ ∧ 0 < v.dt (t,y) := by
    intro t ht y
    have ht' : t ∈ Icc (-2) b := ⟨ht.1,(ht.2.trans hcb).le⟩
    obtain ⟨hg',hv'⟩ := fields h hl v.extension h.lt le_rfl v.inside
      (fun s _ x => congrFun hv (s,x)) ht' y
    have ht'' : good (strip (-2) b U) r (l,t,y) := by
      rcases le_total t 2 with ht₂|ht₂
      · exact F.initial_good h hU hb.le he hl ⟨ht.1,ht₂⟩ y
      · exact hg _ ⟨ht₂,ht.2.le⟩ y
    unfold good at ht''
    rw [hg',hv'] at ht''
    exact ht''
  have hs : (c:WithTop ℝ) ≤ F.S l := by
    refine (F.u l hL).greatest c ?_
    have hlc : -2 < c := by linarith
    have hle : (c:WithTop ℝ) ≤ ↑(b+v.δ) := WithTop.coe_le_coe.mpr
      (hcb.trans (lt_add_of_pos_right _ v.positive)).le
    let q := Local.Maximal.«prefix» v.extension hlc hle
    refine ⟨q,h₀,?_,?_⟩
    · exact fun _ ht y => (hi _ ⟨ht.1,WithTop.coe_lt_coe.mp ht.2⟩ y).1
    · intro t ht y
      have ht' : t ∈ Ico (-2) c := ⟨ht.1,WithTop.coe_lt_coe.mp ht.2⟩
      exact (hi t ht' y).2.trans_eq
        (v.extension.equation_at ⟨ht.1,ht.2.trans_le hle⟩ y)
  refine ⟨hs,fun s hs' y => ?_⟩
  have h₁ : s ∈ domain (-2) (F.S l) := ⟨hs'.1,(WithTop.coe_lt_coe.mpr hs'.2).trans_le hs⟩
  have h₂ : Icc (-2) s ⊆ Icc (-2) b := Icc_subset_Icc_right (hs'.2.trans hcb).le
  have hh := (F.u l hL).agree (F.prepared hL) v.extension.path
    (Local.Maximal.domain_prefix h₁) (h₂.trans v.inside)
    (fun t ht x => (v.derivative (h₂ ht) x).mono h₂) h₀
  rw [F.value_eq hL,show r (l,s,y) = v.r (s,y) from congrFun hv (s,y)]
  exact add_left_cancel (show s + _ = s + _ from hh
    (show (s,y) ∈ Graph.strip (Icc (-2) s) from ⟨right_mem_Icc.mpr hs'.1,mem_univ _⟩))

end Family
end Curvature.Initial.Continuity.Parameters
