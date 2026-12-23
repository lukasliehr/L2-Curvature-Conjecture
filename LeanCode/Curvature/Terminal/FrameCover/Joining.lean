import Curvature.Connection.Temporal.SlabFrame
import Curvature.Terminal.FrameCover.Local

/-!
# Joining a framed cover and one framed interval

Joining part of `st:fd198-2:frame-cover`. For `s < T < v` the old frame on `[0,T)` and the new one
on `[s,v]` agree on `[s,T)`. At every time below T an old prefix gives smoothness and the Coulomb
condition, and from T on the new interval does. The old covering of `[0,w]`, `w = (s+T)/2`,
together with `[s,v]` covers `[0,v]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint ChartSmooth)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)

/-- The interval `[a,b]` with the Fermi frame F and the logarithm φ belongs to the cover. -/
def FramedCover.HasInterval {S : ℝ} {B : Framed S} (h : FramedCover B) (a b : ℝ)
    (F : Fin 3 → Event → X) (φ : Event → Coulomb.Mat₃) : Prop :=
  ∃ i, h.left i = a ∧ h.right i = b ∧ (h.interval i).F = F ∧ (h.interval i).φ = φ

/-- A framed cover from intervals with any finite index type. -/
def FramedCover.ofFinite {S : ℝ} {B : Framed S} {ι : Type} [Fintype ι] (hc : B.Coulomb)
    (left right : ι → ℝ) (interval : ∀ i, FramedInterval B (left i) (right i))
    (cover : ∀ t ∈ Icc 0 S, ∃ i, Icc (left i) (right i) ∈ 𝓝[Icc 0 S] t) : FramedCover B where
  coulomb := hc
  N := Fintype.card ι
  left i := left ((Fintype.equivFin ι).symm i)
  right i := right ((Fintype.equivFin ι).symm i)
  interval i := interval ((Fintype.equivFin ι).symm i)
  cover t ht := by
    obtain ⟨i,hi⟩ := cover t ht
    exact ⟨Fintype.equivFin ι i,by simpa only [Equiv.symm_apply_apply] using hi⟩

/-- Every given interval is one of the cover, with its witnesses. -/
theorem FramedCover.ofFinite_mem {S : ℝ} {B : Framed S} {ι : Type} [Fintype ι] (hc : B.Coulomb)
    (left right : ι → ℝ) (interval : ∀ i, FramedInterval B (left i) (right i))
    (cover : ∀ t ∈ Icc 0 S, ∃ i, Icc (left i) (right i) ∈ 𝓝[Icc 0 S] t) (i : ι) :
    (FramedCover.ofFinite hc left right interval cover).HasInterval (left i) (right i)
      (interval i).F (interval i).φ := by
  have he := (Fintype.equivFin ι).symm_apply_apply i
  exact ⟨Fintype.equivFin ι i,congrArg left he,congrArg right he,
    congrArg (fun k => (interval k).F) he,congrArg (fun k => (interval k).φ) he⟩

section Join

variable {c : ℝ} {hc : 0 < c} {P : SlabMetric (Time.Domain.closedInterval hc)} {T s v : ℝ}

/-- An adapted Coulomb frame e on `[0,T)` over the product P such that every positive compact
prefix has a framed cover. -/
def PrefixFramed (P : SlabMetric (Time.Domain.closedInterval hc)) (T : ℝ)
    (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) : Prop :=
  ∀ r ∈ Ioo 0 T, ∃ B : Framed r, EqOn B.n P.n (slab r) ∧ EqOn B.g P.h (slab r) ∧
    EqOn B.frame e (slab r) ∧ Nonempty (FramedCover B)

namespace FrameCover

open Classical in
/-- The old basis before T, and the normal with the new spatial fields from T on. -/
def joinedBasis (P : SlabMetric (Time.Domain.closedInterval hc)) (T : ℝ)
    (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (E : Fin 3 → Event → X) (z : ChartPoint) :
    Basis (Fin 4) ℝ ChartPoint :=
  if h : T ≤ z.1 ∧ ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = P.T z ∧
      (∀ j : Fin 3, b j.succ = (0,E j z)) ∧ Observer.LorentzFrame (P.metric z).toBilinForm b 0
  then h.2.choose else e z

variable {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint} {E : Fin 3 → Event → X} {z : ChartPoint}

theorem joined_old (h : z.1 < T) : joinedBasis P T e E z = e z :=
  dif_neg fun h' => (h'.1.trans_lt h).false

theorem slab_cut {r v : ℝ} (hr : r ≤ v) :
    slab v ∩ {z : ChartPoint | z.1 < r} = slab r ∩ {z : ChartPoint | z.1 < r} := by
  ext z
  exact ⟨fun h => ⟨⟨⟨h.1.1.1,le_of_lt h.2⟩,h.1.2⟩,h.2⟩,
    fun h => ⟨⟨⟨h.1.1.1,h.1.1.2.trans hr⟩,h.1.2⟩,h.2⟩⟩

theorem slab_tail (hs : 0 ≤ s) : slab v ∩ {z : ChartPoint | s < z.1} =
    (Icc s v ×ˢ univ) ∩ {z : ChartPoint | s < z.1} := by
  ext z
  exact ⟨fun h => ⟨⟨⟨le_of_lt h.2,h.1.1.2⟩,h.1.2⟩,h.2⟩,
    fun h => ⟨⟨⟨hs.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩⟩

variable (hs : 0 ≤ s) (hsT : s < T) (hTv : T < v) (hv : v ≤ c)

/-- The new interval as a closed interval in the product. -/
theorem new_subset (hs : 0 ≤ s) (hv : v ≤ c) :
    Icc s v ⊆ (Time.Domain.closedInterval hc).carrier := Icc_subset_Icc hs hv

variable (new : FramedWindow (narrow P (hsT.trans hTv) (new_subset (hc := hc) hs hv)) E s v)

section Facts

include new

theorem new_basis (hz : z ∈ Icc s v ×ˢ (univ : Set X)) (hT : T ≤ z.1) :
    joinedBasis P T e E z 0 = P.T z ∧ (∀ j : Fin 3, joinedBasis P T e E z j.succ = (0,E j z)) ∧
      Observer.LorentzFrame (P.metric z).toBilinForm (joinedBasis P T e E z) 0 := by
  have hp : z ∈ P.slab := ⟨new_subset hs hv hz.1,hz.2⟩
  have h : T ≤ z.1 ∧ ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = P.T z ∧
      (∀ j : Fin 3, b j.succ = (0,E j z)) ∧
        Observer.LorentzFrame (P.metric z).toBilinForm b 0 :=
    ⟨hT,exists_adapted (P.n_pos hp) fun i j => rotated_orthonormal new.rotated rfl hz i j⟩
  rw [joinedBasis,dif_pos h]
  exact h.2.choose_spec

variable (old : PrefixFramed P T e)
    (agree : ∀ t ∈ Ico s T, ∀ (x : X) (j : Fin 3), E j (t,x) = (e (t,x) j.succ).2)
include old

omit new in
/-- Before T the frame is adapted and orthonormal. -/
theorem old_basis (hz : z.1 ∈ Ico 0 T) : e z 0 = P.T z ∧
    (∀ j : Fin 3, e z j.succ = (0,(e z j.succ).2)) ∧
      Observer.LorentzFrame (P.metric z).toBilinForm (e z) 0 := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz.2
  obtain ⟨B,hn,hg,he,-⟩ := old r ⟨hz.1.trans_lt hr,hr'⟩
  have hz' : z ∈ slab r := ⟨⟨hz.1,hr.le⟩,mem_univ _⟩
  have hm : B.metric z = P.metric z := by
    rw [Lapse.Fields.metric,SlabMetric.metric,hn hz',hg hz']
  refine ⟨?_,fun j => ?_,?_⟩
  · rw [← he hz',B.adapted z hz',Lapse.Fields.T,SlabMetric.T,hn hz']
  · rw [← he hz']
    exact Prod.ext (B.spatial_time hz' j) rfl
  · rw [← he hz',← hm]
    exact B.ortho z hz'

/-- The joined basis is adapted and orthonormal on `[0,v]`. -/
theorem joined_basis (hz : z ∈ slab v) : joinedBasis P T e E z 0 = P.T z ∧
    Observer.LorentzFrame (P.metric z).toBilinForm (joinedBasis P T e E z) 0 := by
  rcases lt_or_ge z.1 T with hT | hT
  · rw [joined_old hT]
    have h := old_basis old ⟨hz.1.1,hT⟩
    exact ⟨h.1,h.2.2⟩
  · have h := new_basis (e := e) hs hsT hTv hv new
      (show z ∈ Icc s v ×ˢ (univ : Set X) from ⟨⟨hsT.le.trans hT,hz.1.2⟩,hz.2⟩) hT
    exact ⟨h.1,h.2.2⟩

include agree

/-- On the new interval the spatial vectors are the new ones. -/
theorem joined_new (hz : z ∈ Icc s v ×ˢ (univ : Set X)) (j : Fin 3) :
    joinedBasis P T e E z j.succ = (0,E j z) := by
  rcases lt_or_ge z.1 T with hT | hT
  · rw [joined_old hT,(old_basis old ⟨hs.trans hz.1.1,hT⟩).2.1 j,agree z.1 ⟨hz.1.1,hT⟩ z.2 j]
  · exact (new_basis hs hsT hTv hv new hz hT).2.1 j

/-- The joined frame vectors are smooth up to the two caps. -/
theorem joined_smooth (i : Fin 4) :
    ChartSmooth (slab v) fun z => joinedBasis P T e E z i := fun z hz => by
  rcases lt_or_ge z.1 T with hT | hT
  · obtain ⟨r,hr,hr'⟩ := exists_between hT
    obtain ⟨B,-,-,he,-⟩ := old r ⟨hz.1.1.trans_lt hr,hr'⟩
    refine extends_local (isOpen_lt continuous_fst continuous_const)
      (slab_cut (hr'.trans hTv).le) (fun y hy => ?_) (B.smooth_e i) ⟨⟨⟨hz.1.1,hr.le⟩,hz.2⟩,hr⟩
    change joinedBasis P T e E y i = B.frame y i
    rw [joined_old (lt_trans hy.2 hr'),he hy.1]
  · have hs' : s < z.1 := hsT.trans_le hT
    refine extends_local (s := Icc s v ×ˢ univ) (isOpen_lt continuous_const continuous_fst)
      (slab_tail hs) (f := (Fin.cons P.T (fun j z => (0,E j z)) : Fin 4 → Event → ChartPoint) i)
      (fun y hy => ?_) ?_ ⟨⟨⟨hs'.le,hz.1.2⟩,hz.2⟩,hs'⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact (joined_basis hs hsT hTv hv new old
          (show y ∈ slab v from ⟨⟨hs.trans hy.1.1.1,hy.1.1.2⟩,hy.1.2⟩)).1
      · exact joined_new hs hsT hTv hv new old agree hy.1 j
    · refine Connection.Temporal.slab_chart.mp ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact smooth_mono (new_subset (hc := hc) hs hv) (Connection.Temporal.smooth_T P)
      · exact Coulomb.slab_pair (Coulomb.slab_const 0) (rotated_smooth new.rotated j)

/-- The product over `[0,v]` with the joined frame. -/
def joinedProduct : Framed v where
  n := P.n
  g := P.h
  frame := joinedBasis P T e E
  length := (hs.trans_lt hsT).trans hTv
  n_pos hz := P.n_pos ⟨⟨hz.1.1,hz.1.2.trans hv⟩,hz.2⟩
  smooth_n := Connection.Temporal.slab_chart.mp
    (smooth_mono (Icc_subset_Icc_right hv) P.smooth_n)
  smooth_g := Connection.Temporal.slab_chart.mp
    (smooth_mono (Icc_subset_Icc_right hv) P.smooth_h)
  symmetric _ hz := P.h_symm ⟨⟨hz.1.1,hz.1.2.trans hv⟩,hz.2⟩
  positive hz := P.h_pos ⟨⟨hz.1.1,hz.1.2.trans hv⟩,hz.2⟩
  ortho _ hz := (joined_basis hs hsT hTv hv new old hz).2
  adapted _ hz := (joined_basis hs hsT hTv hv new old hz).1
  smooth_e := joined_smooth hs hsT hTv hv new old agree

/-- The joined frame satisfies the Coulomb condition. -/
theorem joined_coulomb : (joinedProduct hs hsT hTv hv new old agree).Coulomb := by
  refine (coulomb_framed _).mpr fun z hz j l => ?_
  rcases lt_or_ge z.1 T with hT | hT
  · obtain ⟨r,hr,hr'⟩ := exists_between hT
    obtain ⟨B,hn,hg,he,⟨hB⟩⟩ := old r ⟨hz.1.1.trans_lt hr,hr'⟩
    have hz' : z ∈ slab r := ⟨⟨hz.1.1,hr.le⟩,hz.2⟩
    refine (coulomb_local (P := B.slabMetric)
      (Q := (joinedProduct hs hsT hTv hv new old agree).slabMetric)
      (isOpen_lt continuous_fst continuous_const) (slab_cut (hr'.trans hTv).le)
      (fun _ hy => (hn hy.1).symm) (fun _ hy => (hg hy.1).symm)
      (fun j y hy => ?_) j l ⟨hz',hr⟩).trans ((coulomb_framed B).mp hB.coulomb z hz' j l)
    change (joinedBasis P T e E y j.succ).2 = (B.frame y j.succ).2
    rw [joined_old (lt_trans hy.2 hr'),he hy.1]
  · have hs' : s < z.1 := hsT.trans_le hT
    have hz' : z ∈ Icc s v ×ˢ (univ : Set X) := ⟨⟨hs'.le,hz.1.2⟩,hz.2⟩
    refine (coulomb_local (P := narrow P (hsT.trans hTv) (new_subset hs hv))
      (Q := (joinedProduct hs hsT hTv hv new old agree).slabMetric)
      (isOpen_lt continuous_const continuous_fst) (slab_tail hs) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun j y hy => ?_) j l ⟨hz',hs'⟩).trans (new.coulomb z hz' j l)
    exact congrArg Prod.snd (joined_new hs hsT hTv hv new old agree hy.1 j)

end Facts
end FrameCover

open FrameCover

variable {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint} {E : Fin 3 → Event → X}

/-- **Lemma** `st:fd198-2:frame-cover`, joining. Let the normal product P be given on `[0,c]` with
an adapted Coulomb frame e on `[0,T)` whose positive compact prefixes have framed covers. If a
framed interval `[s,v]`, `0 ≤ s < T < v ≤ c`, agrees with e on `[s,T)`, there is a framed cover
over `[0,v]` of the same product whose frame is e on `[0,T)` and the new one on `[s,v]`. One of
its intervals is `[s,v]` with the given Fermi frame and logarithm. -/
theorem frame_join (hs : 0 ≤ s) (hsT : s < T) (hTv : T < v) (hv : v ≤ c)
    (old : PrefixFramed P T e)
    (new : FramedWindow (narrow P (hsT.trans hTv) (new_subset (hc := hc) hs hv)) E s v)
    (agree : ∀ t ∈ Ico s T, ∀ (x : X) (j : Fin 3), E j (t,x) = (e (t,x) j.succ).2) :
    ∃ (B : Framed v) (h : FramedCover B), B.n = P.n ∧ B.g = P.h ∧
      (∀ z : ChartPoint, z.1 ∈ Ico 0 T → B.frame z = e z) ∧
      (∀ z : ChartPoint, z.1 ∈ Icc s v → B.frame z 0 = P.T z ∧
        ∀ j : Fin 3, B.frame z j.succ = (0,E j z)) ∧
      h.HasInterval s v new.F new.φ := by
  let B := joinedProduct hs hsT hTv hv new old agree
  have hsv := hsT.trans hTv
  obtain ⟨w,hsw,hwT⟩ := exists_between hsT
  have hwv : w ≤ v := (hwT.trans hTv).le
  obtain ⟨B₀,hn,hg,he,⟨h₀⟩⟩ := old w ⟨hs.trans_lt hsw,hwT⟩
  let last : FramedInterval B s v :=
    { lt := hsv
      subset := Icc_subset_Icc_left hs
      F := new.F
      φ := new.φ
      rotated := rotated_shorter (P := narrow P hsv (new_subset hs hv)) Subset.rfl (fun _ _ => rfl)
        (fun _ _ => rfl) hsv le_rfl (left_mem_Icc.mpr hsv.le)
        (fun _ hz j => congrArg Prod.snd (joined_new hs hsT hTv hv new old agree hz j))
        new.rotated }
  let first (j : Fin h₀.N) : FramedInterval B (h₀.left j) (h₀.right j) :=
    shorten (h₀.interval j) (h₀.interval j).lt le_rfl
      ((h₀.interval j).subset.trans (Icc_subset_Icc_right hwv))
      (fun _ hz => (hn ⟨(h₀.interval j).subset hz.1,hz.2⟩).symm)
      (fun _ hz => (hg ⟨(h₀.interval j).subset hz.1,hz.2⟩).symm) fun z hz i => by
        have hz' : z ∈ slab w := ⟨(h₀.interval j).subset hz.1,hz.2⟩
        change (joinedBasis P T e E z i.succ).2 = (B₀.frame z i.succ).2
        rw [joined_old (hz'.1.2.trans_lt hwT),he hz']
  let left : Option (Fin h₀.N) → ℝ := fun o => o.elim s h₀.left
  let right : Option (Fin h₀.N) → ℝ := fun o => o.elim v h₀.right
  let interval : ∀ o, FramedInterval B (left o) (right o) := fun o => match o with
    | none => last
    | some j => first j
  have cover : ∀ t ∈ Icc 0 v, ∃ o, Icc (left o) (right o) ∈ 𝓝[Icc 0 v] t := by
    intro t ht
    rcases lt_or_ge t w with h | h
    · obtain ⟨j,hj⟩ := h₀.cover t ⟨ht.1,h.le⟩
      refine ⟨some j,?_⟩
      have hm : Icc 0 w ∈ 𝓝[Icc 0 v] t := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
          with y hy hy' using ⟨hy.1,le_of_lt hy'⟩
      exact nhdsWithin_le_of_mem hm hj
    · refine ⟨none,?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hsw.trans_le h))] with y hy hy'
        using ⟨le_of_lt hy',hy.2⟩
  refine ⟨B,.ofFinite (joined_coulomb hs hsT hTv hv new old agree) left right interval cover,
    rfl,rfl,fun z hz => joined_old hz.2,fun z hz => ⟨?_,fun j => ?_⟩,
    FramedCover.ofFinite_mem _ left right interval cover none⟩
  · exact (joined_basis hs hsT hTv hv new old
      (show z ∈ slab v from ⟨⟨hs.trans hz.1,hz.2⟩,mem_univ _⟩)).1
  · exact joined_new hs hsT hTv hv new old agree ⟨hz,mem_univ _⟩ j

end Join
end Curvature.Terminal
