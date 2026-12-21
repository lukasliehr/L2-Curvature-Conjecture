import Curvature.Registration.ReferenceExtension.Basic

/-!
# Gluing the terminal coordinate germs and shrinking the domain

Part 6, Lemma 32.11 (`st:registration:reference-extension`). The strict
signature and coordinate inequalities are only needed on the compact
set. This permits a reference with an arbitrary shift elsewhere.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Scalar (Target)
open Sobolev (axis)
open Chart ReferenceExtension

theorem reference_extension {Q E : Set Target} {G : Target → Form Target}
    (hQ : IsCompact Q) (hs : Q ⊆ E)
    (ho : ∃ W, IsOpen W ∧ E = W ∩ {y : Target | y 0 ≤ 0})
    (he : ∀ x ∈ Q, Coarea.ExtendsAt ∞ E x G)
    (hsym : ∀ x ∈ E, ∀ v w, G x v w = G x w v)
    (hframe : ∀ x ∈ Q, ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (G x).toBilinForm b 0)
    (ht : ∀ x ∈ Q, G x (axis 0) (axis 0) < 0)
    (hsp : ∀ x ∈ Q, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G x w w)
    (hv : ∀ x ∈ E, x 0 < 0 → ricci G x = 0) :
    Nonempty (ReferenceExtension Q E G) := by
  obtain ⟨W,hw,rfl⟩ := ho
  obtain ⟨U,F,hu,hqu,huw,hF,ha⟩ :=
    Bel.compact_extension (G := G) hw hQ hs (by
      intro x hx
      obtain ⟨g,D,hd,hx',hg,hg'⟩ := he x hx
      refine ⟨D ∩ W,hd.inter hw,⟨hx',(hs hx).1⟩,inter_subset_right,g,
        hg.mono inter_subset_left,?_⟩
      exact fun _ hy => hg' ⟨⟨hy.1.2,hy.2⟩,hy.1.1⟩)
  let B : Target → Form Target := fun y => (1 / 2 : ℝ) • (F y + (F y).flip)
  have hc : ContDiff ℝ ∞ B :=
    (hF.add ((flipOp (E := Target) (F := ℝ)).contDiff.comp hF)).const_smul (1 / 2 : ℝ)
  have hb (y v w) : B y v w = 1 / 2 * (F y v w + F y w v) := rfl
  have hb' (y v w) : B y v w = B y w v := by rw [hb,hb,add_comm (F y v w)]
  have heq : EqOn B G (U ∩ {y | y 0 ≤ 0}) := by
    intro x hx
    ext v w
    rw [hb,ha hx,hsym x ⟨huw hx.1,hx.2⟩ v w]
    ring
  let V := U ∩ interior {y | Good (B y)}
  have hV : IsOpen V := hu.inter isOpen_interior
  have hQV : Q ⊆ V := by
    intro x hx
    refine ⟨hqu hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hex := heq (show x ∈ _ from ⟨hqu hx,(hs hx).2⟩)
    obtain ⟨b,hb⟩ := hframe x hx
    exact good_near (x := x) (b := b) hc.continuous hb' (by rwa [hex])
      (by rw [hex]; exact ht x hx) (by rw [hex]; exact hsp x hx)
  have hgood (x) (hx : x ∈ V) : Good (B x) :=
    show x ∈ {y | Good (B y)} from interior_subset hx.2
  have hdom : V ∩ {y | y 0 ≤ 0} ⊆ W ∩ {y | y 0 ≤ 0} :=
    fun _ hy => ⟨huw hy.1.1,hy.2⟩
  have heq' : EqOn B G (V ∩ {y | y 0 ≤ 0}) := fun _ hy => heq ⟨hy.1.1,hy.2⟩
  refine ⟨⟨⟨V,hV⟩,B,hQV,hdom,heq',
    ⟨hV,hc.contDiffOn,fun x _ => hb' x,fun _ hy => (hgood _ hy).1⟩,
    fun _ hy => (hgood _ hy).2.1,fun _ hy => (hgood _ hy).2.2.1,
    fun _ hy => (hgood _ hy).2.2.2,?_⟩⟩
  intro x hx hx'
  have hn : {y : Target | y 0 ≤ 0} ∈ 𝓝 x :=
    (EuclideanSpace.proj 0 : Target →L[ℝ] ℝ).continuous.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds hx')
  rw [ricci_eq (heq'.eventuallyEq_of_mem (inter_mem (hV.mem_nhds hx) hn))]
  exact hv x (hdom ⟨hx,hx'.le⟩) hx'

end Curvature.Registration
