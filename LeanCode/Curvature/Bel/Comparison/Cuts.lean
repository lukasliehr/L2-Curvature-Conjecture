import Curvature.Bel.Restrictions.Sums

/-!
# The four comparison cuts

Lemma 19.49 (`st:bel:comparison-cuts:balance`). The upper bound on the
last cut is the minimum of the requested time and the chart cap.
These set equalities include empty cuts and coincident time faces.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Comparison

variable {R : Region}

def untilTime (R : Region) (t : ℝ) := R.omega ∩ {p | p.1 ≤ t}
def optical (Q : Phase R) (v : ℝ) := R.omega ∩ {p | v ≤ Q.u p}
def plus (Q : Phase R) (v s : ℝ) := optical Q v ∩ {p | s ≤ p.1}
def minus (Q : Phase R) (v s : ℝ) := optical Q v ∩ {p | p.1 ≤ s}

def timeCut (R : Region) (t : ℝ) (ht : t ≤ R.final) : Restrictions R :=
  ⟨t,ht,none,none⟩

def opticalCut (Q : Phase R) (v : ℝ) : Restrictions R :=
  ⟨R.final,le_rfl,some (Q,v),none⟩

def plusCut (Q : Phase R) (v s : ℝ) : Restrictions R :=
  ⟨R.final,le_rfl,some (Q,v),some s⟩

def minusCut (Q : Phase R) (v s : ℝ) : Restrictions R :=
  ⟨min s R.final,min_le_right _ _,some (Q,v),none⟩

theorem time_eq (R : Region) (t : ℝ) (ht : t ≤ R.final) :
    (timeCut R t ht).D = untilTime R t := by
  let c := timeCut R t ht
  letI : IsEmpty c.Opt := Restrictions.absent rfl
  letI : IsEmpty c.Low := Restrictions.absent rfl
  ext p
  exact and_congr_right (fun _ => ⟨fun h => h.1,fun h => ⟨h,isEmptyElim,isEmptyElim⟩⟩)

theorem optical_eq (Q : Phase R) (v : ℝ) :
    (opticalCut Q v).D = optical Q v := by
  let c := opticalCut Q v
  letI : IsEmpty c.Low := Restrictions.absent rfl
  let o : c.Opt := ⟨(Q,v),rfl⟩
  ext p
  refine and_congr_right fun hp => ⟨fun h => h.2.1 o,fun h => ⟨hp.2.2.1,?_,isEmptyElim⟩⟩
  intro o'
  rw [Subsingleton.elim o' o]
  exact h

theorem plus_eq (Q : Phase R) (v s : ℝ) :
    (plusCut Q v s).D = plus Q v s := by
  let c := plusCut Q v s
  let o : c.Opt := ⟨(Q,v),rfl⟩
  let t : c.Low := ⟨s,rfl⟩
  ext p
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.2.1 o⟩,h.2.2.2 t⟩
  · intro h
    refine ⟨h.1.1,h.1.1.2.2.1,fun o' => ?_,fun t' => ?_⟩
    · rw [Subsingleton.elim o' o]
      exact h.1.2
    · rw [Subsingleton.elim t' t]
      exact h.2

theorem minus_eq (Q : Phase R) (v s : ℝ) :
    (minusCut Q v s).D = minus Q v s := by
  let c := minusCut Q v s
  letI : IsEmpty c.Low := Restrictions.absent rfl
  let o : c.Opt := ⟨(Q,v),rfl⟩
  ext p
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.2.1 o⟩,(le_min_iff.mp h.2.1).1⟩
  · intro h
    refine ⟨h.1.1,le_min h.2 h.1.1.2.2.1,fun o' => ?_,isEmptyElim⟩
    rw [Subsingleton.elim o' o]
    exact h.1.2

theorem until_compact (R : Region) (t : ℝ) : IsCompact (untilTime R t) :=
  R.compact.inter_right (isClosed_le continuous_fst continuous_const)

theorem optical_compact (Q : Phase R) (v : ℝ) : IsCompact (optical Q v) :=
  (optical_eq Q v) ▸ (opticalCut Q v).compact

theorem plus_compact (Q : Phase R) (v s : ℝ) : IsCompact (plus Q v s) :=
  (plus_eq Q v s) ▸ (plusCut Q v s).compact

theorem minus_compact (Q : Phase R) (v s : ℝ) : IsCompact (minus Q v s) :=
  (minus_eq Q v s) ▸ (minusCut Q v s).compact

theorem late_empty (R : Region) {t : ℝ} (ht : R.final < t) : R.omega ∩ R.leaf t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  exact ht.not_ge (hp.2.2 ▸ hp.1.2.2.1)

theorem time_trace (R : Region) (t : ℝ) :
    untilTime R t ∩ R.leaf t = R.omega ∩ R.leaf t := by
  ext p
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2.le⟩,h.2⟩⟩

theorem optical_trace (Q : Phase R) (v : ℝ) :
    optical Q v ∩ Q.level v = R.omega ∩ Q.level v := by
  ext p
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2.ge⟩,h.2⟩⟩

end Comparison
end Curvature.Bel
