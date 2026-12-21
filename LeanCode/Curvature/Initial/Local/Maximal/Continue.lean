import Curvature.Initial.Local.Maximal.Start
import Curvature.Initial.Local.Maximal.Union

/-!
# Restart strictly before a finite upper endpoint

Corollary 44.5(b). All bounds required of the old graph are imposed
strictly before the endpoint. The uniform margins pass to the endpoint
on the new closed window. Agreement on the open overlap lets the new
path supply all time jets at the old endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs)

variable {a b d e B t R : ℝ} {g k : Field} {r₀ : Plane → ℝ}
    (u : Maximal g k a r₀ ↑b)

private theorem before (ht : t ∈ Ico a b) : t ∈ domain a ↑b :=
  ⟨ht.1,WithTop.coe_lt_coe.mpr ht.2⟩

private theorem overlap (D : Prepared R g k) (p : Continuation.Path (Icc d e))
    (hp : Solves g k p) (had : a < d) (hbe : b < e)
    (h₀ : ∀ y, p.height (d,y) = u.solution.f (d,y)) (ht : t ∈ Ico d b) :
    ∀ y, u.solution.f (t,y) = p.height (t,y) := by
  have hx : Icc d t ⊆ domain a ↑b :=
    fun s hs => before ⟨had.le.trans hs.1,hs.2.trans_lt ht.2⟩
  have hy : Icc d t ⊆ Icc d e := Icc_subset_Icc_right (ht.2.trans hbe).le
  exact fun y => Continuation.Path.unique_on D.continuation u.solution.path p hx hy
    (fun s hs z => (u.solution.time_derivative (hx hs) z).mono hx)
    (fun s hs z => (hp s (hy hs) z).mono hy) (fun z => (h₀ z).symm)
    (show (t,y) ∈ strip (Icc d t) from ⟨right_mem_Icc.mpr ht.1,mem_univ _⟩)

private theorem join (p : Continuation.Path (Icc d e)) (hp : Solves g k p)
    (had : a < d) (hdb : d < b) (hb : b < B) (hB : B ≤ e)
    (he : ∀ t ∈ Ico d b, ∀ y, u.solution.f (t,y) = p.height (t,y))
    (hs : ∀ t ∈ Ico b B, ∀ y, ‖Graph.slope p.height (t,y)‖ < ε₀ ∧
      0 < rhs g k p.height (t,y)) :
    B ∈ endpoints g k a r₀ := by
  let A : Orders := fun j s => if s < b then u.solution.path.order j s else p.order j s
  have hab := had.trans hdb
  have hi (y : Plane) : Hs.realRepresentative (A 2 a) y = r₀ y := by
    simp only [A,if_pos hab]
    exact add_left_cancel (u.initial y)
  refine glue (WithTop.coe_lt_coe.mpr (hab.trans hb)) hi ?_
  rw [Continuation.domain_coe]
  intro t ht
  rcases lt_or_ge t b with h | h
  · have hx : t ∈ domain a ↑b := before ⟨ht.1,h⟩
    refine local_solution u.solution hx (u.slope t hx) (u.speed t hx) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
        with s hs hs' using before ⟨hs.1,hs'⟩
    · intro j
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hsb
      exact if_pos hsb
  have hdt := hdb.trans_le h
  have hde := hdb.trans (hb.trans_le hB)
  have ht' : t ∈ Ico b B := ⟨h,ht.2⟩
  have hm : Icc d e ∈ 𝓝[Ico a B] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hdt)]
      with s hs hs' using ⟨hs'.le,hs.2.le.trans hB⟩
  refine ⟨_,p,hm,fun j => p.smooth j _ _ hde Subset.rfl,?_,hp,fun y => (hs t ht' y).1,
    fun y => (hs t ht' y).2⟩
  intro j
  filter_upwards [self_mem_nhdsWithin,hm] with s hsa hse
  change (if s < b then u.solution.path.order j s else p.order j s) = _
  split
  · next hsb =>
      exact slice_order u.solution.path p (before ⟨hsa.1,hsb⟩) hse (he s ⟨hse.1,hsb⟩) j
  · rfl

theorem no_extension (D : Prepared R g k) (p : Continuation.Path (Icc d e))
    (hp : Solves g k p) (had : a < d) (hdb : d < b) (hbe : b < e)
    (h₀ : ∀ y, p.height (d,y) = u.solution.f (d,y))
    {c P : ℝ} (hc : 0 < c) (hP : P < ε₀)
    (hs : ∀ t ∈ Ico a b, ∀ y, ‖Graph.slope u.solution.f (t,y)‖ ≤ P)
    (hv : ∀ t ∈ Ico a b, ∀ y, c ≤ u.solution.dt (t,y)) : False := by
  have he (t) (ht : t ∈ Ico d b) := overlap u D p hp had hbe h₀ ht
  have hm : b ∈ closure {t | t ∈ Icc d e ∧ margin g k p P c t} := by
    have h : b ∈ closure (Ico d b) := by
      rw [closure_Ico hdb.ne]
      exact right_mem_Icc.mpr hdb.le
    refine closure_mono (fun t ht => ?_) h
    have hta : t ∈ Ico a b := ⟨had.le.trans ht.1,ht.2⟩
    refine ⟨⟨ht.1,(ht.2.trans hbe).le⟩,fun y => ?_⟩
    rw [← slice_slope (he t ht),← Continuation.Windows.slice_rhs g k (he t ht),
      ← u.solution.equation_at (before hta) y]
    exact ⟨hs t hta y,hv t hta y⟩
  obtain ⟨B,hb,hB,h⟩ := persist p (hdb.trans hbe) hp ⟨hdb.le,hbe⟩ hP hc hm
  exact hb.not_ge (WithTop.coe_le_coe.mp (u.greatest B (join u p hp had hdb hb hB he h)))

theorem contradiction (D : Prepared R g k) (hr : Restart g k) {K c P : ℝ}
    (hc : 0 < c) (hP : P < ε₀)
    (hk : ∀ t ∈ Ico a b, ‖u.solution.path.order 6 t‖ ≤ K)
    (hs : ∀ t ∈ Ico a b, ∀ y, ‖Graph.slope u.solution.f (t,y)‖ ≤ P)
    (hv : ∀ t ∈ Ico a b, ∀ y, c ≤ u.solution.dt (t,y)) : False := by
  have hab := WithTop.coe_lt_coe.mp u.solution.span
  obtain ⟨T,hT,h⟩ := hr K ((norm_nonneg _).trans (hk a (left_mem_Ico.mpr hab)))
  obtain ⟨d,hd,hdb⟩ := exists_between (max_lt hab (sub_lt_self b hT))
  obtain ⟨had,hd'⟩ := max_lt_iff.mp hd
  have ht : d ∈ Ico a b := ⟨had.le,hdb⟩
  obtain ⟨p,hp,h₀⟩ := h d (fun j => u.solution.path.order j d)
    (fun j => u.solution.path.common j d (before ht)) (hk d ht)
    (fun y => (congrArg norm (order_slope u.solution.path (before ht) y)).le.trans ((hs d ht y).trans hP.le))
  refine no_extension u D p hp had hdb (by linarith) ?_ hc hP hs hv
  intro y
  exact (h₀ y).trans (congrArg (d + ·)
    (congrFun (u.solution.path.remainder_eq (by decide : 2 ≤ 6) (before ht)) y).symm)

end Curvature.Initial.Local.Maximal
