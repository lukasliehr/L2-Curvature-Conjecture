import Curvature.Initial.Continuity.Parameters.Extend

/-!
# Weighted parameter control on an extended strip

Lemma 53.31. Restrict the joined graph to a common closed interval
strictly below an admissible endpoint. This keeps the original
maximal graphs throughout the open parameter neighbourhood.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters.Family
open Parabolic
open Parabolic.Graph (Field Label Plane)
open Parabolic.Continuation
open Curvature.Parabolic.Pointwise (Point strip core)
open Curvature.Parabolic.Continuation.Parameters

variable {U K : Set Plane} (F : Family)

def Extension (K : Set Plane) : Prop :=
  ∃ (V : Set Plane) (d : ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ F.Λ ∧ 0 < d ∧
    (∀ l ∈ V, ((2+d : ℝ) : WithTop ℝ) < F.S l) ∧
    ContDiffOn ℝ ∞ F.value (strip (-2) (2+d) V) ∧ Bounds V (2+d) F.value

theorem terminal (l : Plane) (h : F.Extension {l}) (y : Plane) :
    ContDiffAt ℝ ∞ F.value (l,2,y) := by
  obtain ⟨V,d,ho,hV,_,hd,_,hs,_⟩ := h
  have hi : IsOpen (core (-2) (2+d) V) := ho.prod (isOpen_Ioo.prod isOpen_univ)
  have he : (l,(2:ℝ),y) ∈ core (-2) (2+d) V :=
    ⟨hV (mem_singleton _),⟨by norm_num,lt_add_of_pos_right _ hd⟩,mem_univ _⟩
  exact hs.contDiffAt (mem_of_superset (hi.mem_nhds he)
    (fun _ hz => ⟨hz.1,Ioo_subset_Icc_self hz.2.1,hz.2.2⟩))

variable (ha : ∀ l : F.dataSet.Λ, Nonempty (Windows.Cover F.dataSet l))
include ha

theorem agrees (hU : U ⊆ F.Λ) :
    EqOn (Join.value F.dataSet) F.value (strip (-2) 2 U) := by
  rintro ⟨l,s,y⟩ ⟨hl,hs,_⟩
  have h := Join.supplied ha ⟨l,hU hl⟩ (s := s) hs y
  exact h.trans (F.value_eq (hU hl) (s,y)).symm

theorem original : Weighted.Incoming (-2) 2 1 F.Λ F.value :=
  incoming_congr (Join.full ha) (F.agrees ha Subset.rfl).symm

theorem longer (hk : IsCompact K) (hK : K ⊆ F.Λ) : F.Extension K := by
  obtain ⟨δ,hδ,_,h₁,h₂,hr,_,he⟩ := Join.extend ha hk hK
  let U := Join.region F.dataSet δ
  let r := Join.value F.dataSet
  have h : Weighted.Incoming (-2) (2+δ) 1 U r := hr
  have hU : U ⊆ F.Λ := h₂
  have hg (l) (hl : l ∈ U) (y) : good (strip (-2) (2+δ) U) r (l,2,y) :=
    F.initial_good h hU (le_add_of_nonneg_right hδ.le) (F.agrees ha hU) hl
      (right_mem_Icc.mpr (by norm_num)) y
  obtain ⟨V,ho,hV,hs,B,hB,hb,hg'⟩ := gaps h (lt_add_of_pos_right _ hδ) hk h₁ hg
  have H (l) (hl : l ∈ V) :
      (B:WithTop ℝ) ≤ F.S l ∧
        ∀ s ∈ Ico (-2) B, ∀ y, F.value (l,s,y) = r (l,s,y) := by
    obtain ⟨v,_,hv⟩ := he l (hs hl)
    exact F.identify h hU (lt_add_of_pos_right _ hδ) (F.agrees ha hU)
      (hs hl) hB hb (hg' l hl) v hv
  obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hB)
  have hdB : 2 + d < B := by linarith
  have hw : Weighted.Incoming (-2) (2+d) 1 V F.value := by
    refine incoming_congr (incoming_mono h ho hs (by linarith : (-2:ℝ) < 2+d)
      (hdB.trans hb).le) ?_
    rintro ⟨l,s,y⟩ ⟨hl,ht,_⟩
    exact (H l hl).2 s ⟨ht.1,ht.2.trans_lt hdB⟩ y
  exact ⟨V,d,ho,hV,hs.trans hU,hd,fun l hl =>
    (WithTop.coe_lt_coe.mpr hdB).trans_le (H l hl).1,hw.smooth,bounds hw⟩

end Curvature.Initial.Continuity.Parameters.Family
