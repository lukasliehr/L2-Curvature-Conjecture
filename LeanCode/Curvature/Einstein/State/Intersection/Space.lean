import Curvature.Einstein.State.Basic
import Curvature.Sobolev.Homogeneous
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# L⁶ ∩ L∞ with the sum norm

For `st:a15-wave:iteration`, use the linear subspace of agreeing
pairs of actual Lebesgue classes. Thus one representative describes
both components and the induced norm is their sum.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration
open scoped Curvature.Sobolev.Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Six (V : Type*) [NormedAddCommGroup V] := Lp V 6 (volume : Measure Domain)
abbrev Sup (V : Type*) [NormedAddCommGroup V] := Lp V ⊤ (volume : Measure Domain)

def Intersection (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (WithLp 1 (Six V × Sup V)) where
  carrier := {u | (u.fst : Domain → V) =ᵐ[volume] u.snd}
  zero_mem' := (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' {x y} hx hy := by
    change (x.fst : Domain → V) =ᵐ[volume] x.snd at hx
    change (y.fst : Domain → V) =ᵐ[volume] y.snd at hy
    exact (Lp.coeFn_add x.fst y.fst).trans
      ((hx.add hy).trans (Lp.coeFn_add x.snd y.snd).symm)
  smul_mem' r x hx := by
    change (x.fst : Domain → V) =ᵐ[volume] x.snd at hx
    exact (Lp.coeFn_smul r x.fst).trans
      ((hx.const_smul r).trans (Lp.coeFn_smul r x.snd).symm)

namespace Intersection

theorem agree (w : Intersection V) : (w.val.fst : Domain → V) =ᵐ[volume] w.val.snd := w.property

def ofMem {u : Domain → V} (hu : MemLp u 6 volume) (hv : MemLp u ⊤ volume) : Intersection V :=
  ⟨WithLp.toLp 1 (hu.toLp u,hv.toLp u),hu.coeFn_toLp.trans hv.coeFn_toLp.symm⟩

theorem norm_eq (w : Intersection V) : ‖w‖ = ‖w.val.fst‖ + ‖w.val.snd‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem norm_eq_of_ae {w : Intersection V} {u : Domain → V}
    (hu : (w.val.fst : Domain → V) =ᵐ[volume] u) :
    ‖w‖ = (eLpNorm u 6 volume).toReal + (eLpNorm u ⊤ volume).toReal := by
  have hv : (w.val.snd : Domain → V) =ᵐ[volume] u := (Intersection.agree w).symm.trans hu
  rw [norm_eq,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hu,eLpNorm_congr_ae hv]

theorem ext {w v : Intersection V} (he : (w.val.fst : Domain → V) =ᵐ[volume] v.val.fst) :
    w = v := by
  have h : (w.val.snd : Domain → V) =ᵐ[volume] v.val.snd :=
    (Intersection.agree w).symm.trans (he.trans (Intersection.agree v))
  exact Subtype.ext ((WithLp.equiv _ _).injective (Prod.ext (Lp.ext he) (Lp.ext h)))

end Intersection

def IntersectionPath (I : Set ℝ) (u : Field V) : Prop :=
  ∃ w : ℝ → Intersection V, ContinuousOn w I ∧
    ∀ t ∈ I, (w t).val.fst =ᵐ[volume] u t

namespace IntersectionPath

variable {I I' : Set ℝ} {u v : Field V}

theorem mono (hu : IntersectionPath I u) (hs : I' ⊆ I) : IntersectionPath I' u := by
  obtain ⟨w,hw,he⟩ := hu
  exact ⟨w,hw.mono hs,fun _ ht => he _ (hs ht)⟩

theorem congr (hu : IntersectionPath I u) (he : EqOn u v I) : IntersectionPath I v := by
  obtain ⟨w,hw,h⟩ := hu
  exact ⟨w,hw,fun t ht => (h _ ht).trans (EventuallyEq.of_eq (he ht))⟩

theorem add (hu : IntersectionPath I u) (hv : IntersectionPath I v) :
    IntersectionPath I (u+v) := by
  obtain ⟨w,hw,h⟩ := hu
  obtain ⟨z,hz,h'⟩ := hv
  exact ⟨w+z,hw.add hz,fun r hr => (Lp.coeFn_add (w r).val.fst (z r).val.fst).trans
    ((h r hr).add (h' r hr))⟩

theorem constant (I : Set ℝ) {u : Domain → V} (hu : MemLp u 6 volume)
    (hv : MemLp u ⊤ volume) : IntersectionPath I (fun _ => u) :=
  ⟨fun _ => Intersection.ofMem hu hv,continuousOn_const,fun _ _ => hu.coeFn_toLp⟩

theorem realized (hu : IntersectionPath I u) :
    ∃ w : ℝ → Intersection V, ContinuousOn w I ∧ ∀ t ∈ I,
      ((w t).val.fst : Domain → V) =ᵐ[volume] u t ∧
      ((w t).val.snd : Domain → V) =ᵐ[volume] u t ∧
      ‖w t‖ = (eLpNorm (u t) 6 volume).toReal + (eLpNorm (u t) ⊤ volume).toReal := by
  obtain ⟨w,hw,h⟩ := hu
  exact ⟨w,hw,fun t ht => ⟨h _ ht,(Intersection.agree (w t)).symm.trans (h _ ht),
    Intersection.norm_eq_of_ae (h _ ht)⟩⟩

end IntersectionPath
end Curvature.Einstein.Iteration
