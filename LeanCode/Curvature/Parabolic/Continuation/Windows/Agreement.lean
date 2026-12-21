import Curvature.Parabolic.Continuation.Windows.Basic
import Curvature.Parabolic.Continuation.Uniqueness

/-!
# Agreement on initial segments and full overlaps

For `st:fd023-1:restart-windows` apply interval uniqueness from the
later starting point. Only that point needs to belong to the initial
strip when comparing two restart windows. The comparison therefore
also applies beyond the prescribed end.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane rhs)
open Sobolev (Domain Hs)
variable {d : ℕ} {p : Parameters d} {c b T : ℝ} {ht : 0 < T} {U : Set (Domain d)}

theorem supplied {l : Domain d} (hl : l ∈ p.Λ) (hc : c ∈ p.interval)
    (F : Pointwise.Family (lt_add_of_pos_right c ht) U) (hu : l ∈ U)
    (he : ∀ s ∈ Icc c (c+T), ∀ x : Plane, HasDerivWithinAt
      (fun t => (path F hu).height (t,x)) (rhs (p.g l) (p.k l) (path F hu).height (s,x))
        (Icc c (c+T)) s)
    (hi : ∀ x, (path F hu).height (c,x) = p.f ⟨l,hl⟩ (c,x))
    (s : ℝ) (hs : s ∈ Icc c (c+T)) (hp : s ∈ p.interval) (x : Plane) :
    F.value (l,s,x) = p.r ⟨l,hl⟩ (s,x) := by
  have hw : Icc c s ⊆ Icc c (c+T) := Icc_subset_Icc_right hs.2
  have hg : Icc c s ⊆ p.interval := Icc_subset_Icc hc.1 hp.2
  let hu' := p.solution l hl
  have hh := Path.unique_on (p.data l hl) (path F hu) hu'.extension.path
    hw (hg.trans hu'.inside) (fun t h x => (he t (hw h) x).mono hw)
    (fun _ h x => (hu'.derivative (hg h) x).mono hg) hi
  exact add_left_cancel (show s + F.value (l,s,x) = s + p.r ⟨l,hl⟩ (s,x) from
    hh (show (s,x) ∈ Graph.strip (Icc c s) from ⟨right_mem_Icc.mpr hs.1,mem_univ _⟩))

theorem Window.overlap (W : Window p U c ht) (Z : Window p U b ht) (hcb : c ≤ b)
    {l : Domain d} (hl : l ∈ U) {s : ℝ} (hw : s ∈ Icc c (c+T)) (hz : s ∈ Icc b (b+T))
    (x : Plane) : W.family.value (l,s,x) = Z.family.value (l,s,x) := by
  have h₁ : Icc b s ⊆ Icc c (c+T) := Icc_subset_Icc hcb hw.2
  have h₂ : Icc b s ⊆ Icc b (b+T) := Icc_subset_Icc_right hz.2
  have h₀ (y) : (path W.family hl).height (b,y) = (path Z.family hl).height (b,y) := by
    change b + W.family.value (l,b,y) = b + Z.family.value (l,b,y)
    have hb := left_mem_Icc.mpr hz.1
    rw [W.agrees _ hl _ (h₁ hb) Z.start,Z.agrees _ hl _ (h₂ hb) Z.start]
  have hh := Path.unique_on (p.data l (W.subset hl)) (path W.family hl) (path Z.family hl)
    h₁ h₂ (fun t h x => (W.equation l hl t (h₁ h) x).mono h₁)
    (fun t h x => (Z.equation l hl t (h₂ h) x).mono h₂) h₀
  exact add_left_cancel (show s + W.family.value (l,s,x) = s + Z.family.value (l,s,x) from
    hh (show (s,x) ∈ Graph.strip (Icc b s) from ⟨right_mem_Icc.mpr hz.1,mem_univ _⟩))

end Curvature.Parabolic.Continuation.Windows
