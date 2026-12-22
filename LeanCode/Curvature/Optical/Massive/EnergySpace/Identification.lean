import Curvature.Optical.Massive.EnergySpace.Sums
import Curvature.Optical.Massive.Sobolev

/-!
# Identification with the closed form-domain gradient

For `st:fm110-2:energy-space`, project the slice H¹ class back
onto the actual constrained graph. Each old tensor list has the
coordinate derivative given by the weak equation, and hence the
specified covector is exactly the form gradient on that leaf.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Heat.Parameter (Time)
open scoped Sharp.Frame.Leaf


variable {s C₀ h η K : ℝ} (F : Family C₀ h η s) {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {L : Leaf K} (R : Projection L p q)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

theorem leaf_entries (d : R.Domain) (a : ι) :
    ⇑(L.read (p a + q a) (L.include₁ _ (d.val a))) =ᵐ[volume]
      (fun x => R.forward (R.iota d) x a) := by
  have he := Sums.part_ae a (R.forward (R.iota d))
  have hj : Sums.part a (R.forward (R.iota d)) = L.read _ (L.include₁ _ (d.val a)) :=
    (part_read L (Graph.inclusion L p q d.val) a).trans
      (congrArg (L.read _) (Graph.inclusion_part L d.val a))
  rw [← hj]
  exact he

theorem leaf_gradient (d : R.Domain) {f : X → Ambient p q} {g : X → Gradient 2 (Ambient p q)}
    (he : ⇑(R.forward (R.iota d)) =ᵐ[volume] f) (hw : HasWeakGradient ⊤ f g) :
    ∀ᵐ x ∂volume, ∀ i a, g x i a =
      L.coord (L.gradient₁ _ (d.val a)) x i + L.correction x (axis i) (f x a) := by
  have hm (a : ι) : ∀ᵐ x ∂volume, ∀ i, g x i a =
      L.coord (L.gradient₁ _ (d.val a)) x i + L.correction x (axis i) (f x a) := by
    let V := fun a => ListSpace (p a + q a)
    let T := PiLp.proj 2 (𝕜 := ℝ) V a
    have hu : ⇑(L.read _ (L.include₁ _ (d.val a))) =ᵐ[volume] T ∘ f :=
      (leaf_entries R d a).trans (he.fun_comp T)
    have hder (i : Fin 2) : ∀ᵐ x ∂volume, L.weakGradient (d.val a) x i = g x i a := by
      have hh := ((L.is_weakGradient (d.val a)).2 i).eq_of_source
        ((hw.2 i).postcomp T) (ae_restrict_of_ae hu)
      rw [Opens.coe_top,Measure.restrict_univ] at hh
      exact hh
    filter_upwards [L.gradient_limit (d.val a),ae_all_iff.mpr hder,hu] with x hx hd hv
    intro i
    refine (hd i).symm.trans ((hx i).trans ?_)
    exact congrArg (fun z => L.coord (L.gradient₁ _ (d.val a)) x i + L.correction x (axis i) z) hv
  filter_upwards [ae_all_iff.mpr hm] with x hx using fun i a => hx a i

theorem leaf_graph (U : Hs.realSpace 1 2 (Ambient p q)) {f : X → Ambient p q}
    (he : ⇑(Hs.realPhysical zero_le_one U) =ᵐ[volume] f)
    (hp : ∀ᵐ x ∂volume, R.P x (f x) = f x) :
    ∃ d : R.Domain, ⇑(R.forward (R.iota d)) =ᵐ[volume] f := by
  obtain ⟨d,hd,_⟩ := R.back_one U
  refine ⟨d,?_⟩
  rw [hd]
  filter_upwards [R.forward_back (Hs.realPhysical zero_le_one U),he,hp] with x hx hv hf
  rw [hx,hv,hf]

theorem on_leaf (U : Hs.realSpace 1 2 (Ambient p q)) {f : X → Ambient p q}
    {w : X → Gradient 2 (Ambient p q)}
    (he : ⇑(Hs.realPhysical zero_le_one U) =ᵐ[volume] f)
    (hu : HasWeakGradient ⊤ f (fun x => w x + sumMatrix p q L x (f x)))
    (hp : ∀ᵐ x ∂volume, R.P x (f x) = f x) :
    ∃ d : R.Domain, ⇑(R.forward (R.iota d)) =ᵐ[volume] f ∧
      ∀ᵐ x ∂volume, ∀ i a, w x i a = L.coord (L.gradient₁ _ (d.val a)) x i := by
  let d := (leaf_graph R U he hp).choose
  have hd : ⇑(R.forward (R.iota d)) =ᵐ[volume] f := (leaf_graph R U he hp).choose_spec
  refine ⟨d,hd,(leaf_gradient R d hd hu).mono fun x hx => ?_⟩
  intro i a
  have hh : w x i a + L.correction x (axis i) (f x a) =
      L.coord (L.gradient₁ _ (d.val a)) x i + L.correction x (axis i) (f x a) := hx i a
  exact add_right_cancel hh

theorem identification (R : F.Bundle p q) {v : Base → Ambient p q}
    {w : Base → Gradient 2 (Ambient p q)}
    (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (h : (listShift F p q).Weak v w)
    (hp : ∀ᵐ t ∂time s, ∀ᵐ x ∂volume, (R (clock F t)).P x (v (t,x)) = v (t,x)) :
    ∀ᵐ t ∂time s, ∃ d : (R (clock F t)).Domain,
      ⇑((R (clock F t)).forward ((R (clock F t)).iota d)) =ᵐ[volume] (fun x => v (t,x)) ∧
      ∀ᵐ x ∂volume, ∀ i a,
        w (t,x) i a = (F.leaf (clock F t)).coord
          ((F.leaf (clock F t)).gradient₁ _ (d.val a)) x i := by
  have hg := (listShift F p q).recover hv hw h
  let U := (spatial_of_gradient hv hg).choose
  have hU : Spatial s v U := (spatial_of_gradient hv hg).choose_spec
  exact (hp.and (hg.weak.and hU.ae)).mono fun t ht =>
    on_leaf (R (clock F t)) (U t) (f := fun x => v (t,x)) (w := fun x => w (t,x))
      ht.2.2 ht.2.1 ht.1

end Curvature.Optical.Massive.EnergySpace
