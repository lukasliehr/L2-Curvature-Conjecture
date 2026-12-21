import Curvature.Parabolic.Continuation.Windows.Regularity

/-!
# Common values for all parameter neighbourhoods

For `sc:paracont:parameters` two restart windows may have different
durations. If a common time is beyond the original strip, both
windows contain its final time. Compare from that time onwards.
The resulting order classes are independent of every local choice.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Parameters.Join
open Sobolev (Domain Hs)
open Graph (Plane)
open Pointwise (Point)
open Windows (Window Cover path)
variable {d : ℕ} {p : Parameters d} {c b T S s : ℝ} {ht : 0 < T} {hs : 0 < S}
    {U V : Set (Domain d)} {z : Domain d}

theorem compare (W : Window p U c ht) (Z : Window p V b hs)
    (hu : z ∈ U) (hv : z ∈ V)
    (hw : s ∈ Icc c (c+T)) (hz : s ∈ Icc b (b+S)) (x : Plane) :
    W.family.value (z,s,x) = Z.family.value (z,s,x) := by
  rcases le_or_gt s p.b with h|h
  · have hi : s ∈ p.interval := ⟨W.start.1.trans hw.1,h⟩
    rw [W.agrees z hu s hw hi,Z.agrees z hv s hz hi]
  have h₁ : Icc p.b s ⊆ Icc c (c+T) := Icc_subset_Icc W.start.2 hw.2
  have h₂ : Icc p.b s ⊆ Icc b (b+S) := Icc_subset_Icc Z.start.2 hz.2
  have h₀ (y) : (path W.family hu).height (p.b,y) = (path Z.family hv).height (p.b,y) := by
    change p.b + W.family.value (z,p.b,y) = p.b + Z.family.value (z,p.b,y)
    have hb := left_mem_Icc.mpr h.le
    have hi := right_mem_Icc.mpr p.span.le
    rw [W.agrees z hu _ (h₁ hb) hi,Z.agrees z hv _ (h₂ hb) hi]
  have hh := Path.unique_on (p.data z (W.subset hu)) (path W.family hu) (path Z.family hv)
    h₁ h₂ (fun t h x => (W.equation z hu t (h₁ h) x).mono h₁)
    (fun t h x => (Z.equation z hv t (h₂ h) x).mono h₂) h₀
  exact add_left_cancel (show s + W.family.value (z,s,x) = s + Z.family.value (z,s,x) from
    hh (show (s,x) ∈ Graph.strip (Icc p.b s) from ⟨right_mem_Icc.mpr h.le,mem_univ _⟩))

def Realizes (p : Parameters d) (j : ℕ) (z : Domain d) (s : ℝ) (u : H j) : Prop :=
  ∃ (U : Set (Domain d)) (c T : ℝ) (ht : 0 < T) (W : Window p U c ht),
    z ∈ U ∧ s ∈ Icc c (c+T) ∧ u = W.family.sectionAt 0 j z s

def order (p : Parameters d) (j : ℕ) (z : Domain d) (s : ℝ) :=
  Classical.epsilon (Realizes p j z s)

theorem order_eq (W : Window p U c ht) (hu : z ∈ U) (hw : s ∈ Icc c (c+T)) (j : ℕ) :
    order p j z s = W.family.sectionAt 0 j z s := by
  have he : Realizes p j z s (order p j z s) :=
    Classical.epsilon_spec (show ∃ u, Realizes p j z s u from ⟨_,U,c,T,ht,W,hu,hw,rfl⟩)
  obtain ⟨V,b,S,hS,Z,hv,hz,hz'⟩ := he
  rw [hz']
  apply Hs.realPhysical_injective (Nat.cast_nonneg j)
  apply Lp.ext
  rw [show Z.family.sectionAt 0 j z s = Z.family.V 0 j z ⟨s,hz⟩ from
    Z.family.sectionAt_coe _ _ z ⟨s,hz⟩,
    show W.family.sectionAt 0 j z s = W.family.V 0 j z ⟨s,hw⟩ from
    W.family.sectionAt_coe _ _ z ⟨s,hw⟩]
  exact (Z.family.time_ae hv hz 0 j).symm.trans
    ((EventuallyEq.of_eq (funext (compare Z W hv hu hz hw))).trans
      (W.family.time_ae hu hw 0 j))

def value (p : Parameters d) (w : Point (Domain d)) :=
  Hs.realRepresentative (order p 2 w.1 w.2.1) w.2.2

theorem value_eq (W : Window p U c ht) (hu : z ∈ U) (hw : s ∈ Icc c (c+T)) (x : Plane) :
    value p (z,s,x) = W.family.value (z,s,x) :=
  congrArg (fun u => Hs.realRepresentative u x) (order_eq W hu hw 2)

theorem agrees (W : Window p U c ht) :
    EqOn (value p) W.family.value (Pointwise.strip c (c+T) U) :=
  fun _ hw => value_eq W hw.1 hw.2.1 _

end Curvature.Parabolic.Continuation.Parameters.Join
