import Curvature.Elliptic.Conventions.Basic
import Curvature.Extension.Ball.Density.Approximation

/-!
# Closed graphs with the sum of the L² norms

A graph contains one input and its next derivative tuple. This gives
the same construction for H¹, H² and X, with a different previous slot.
All scalar multiples commute with the real test identities.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic

open Sobolev

variable {V A 𝕜 : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem WeakGradient.congr {u v : Field V} {G H : Field (Form V)} {U : Region}
    (h : WeakGradient U u G) (hu : u =ᵐ[vol U] v) (hg : G =ᵐ[vol U] H) :
    WeakGradient U v H := by
  refine ⟨h.1.congr hu, fun j ↦ (h.2 j).congr hu ?_⟩
  filter_upwards [hg] with x hx using congrArg (fun w : Form V ↦ w j) hx

theorem WeakGradient.congr_top {u v : Field V} {G H : Field (Form V)}
    (h : WeakGradient ⊤ u G) (hu : u =ᵐ[volume] v) (hg : G =ᵐ[volume] H) :
    WeakGradient ⊤ v H :=
  WeakGradient.congr h (ae_restrict_of_ae hu) (ae_restrict_of_ae hg)

theorem WeakGradient.add {u v : Field V} {G H : Field (Form V)} {U : Region}
    (h : WeakGradient U u G) (h' : WeakGradient U v H) :
    WeakGradient U (u+v) (G+H) :=
  ⟨h.1.add h'.1, fun i ↦ (h.2 i).add (h'.2 i)⟩

theorem WeakGradient.zero (U : Region) :
    WeakGradient U (0 : Field V) (0 : Field (Form V)) :=
  ⟨locallyIntegrableOn_zero, fun _ ↦
    ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ ↦ by simp⟩⟩

theorem WeakGradient.unique_top [CompleteSpace V] {u : Field V}
    {G H : L2Field (Form V)} (h : WeakGradient ⊤ u G) (h' : WeakGradient ⊤ u H) : G = H :=
  Lp.ext (by simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using h.unique h')

variable [RCLike 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [CompleteSpace V]

theorem WeakGradient.smul {u : Field V} {G : Field (Form V)} {U : Region}
    (h : WeakGradient U u G) (a : 𝕜) :
    WeakGradient U (a • u) (a • G) := by
  let L : V →L[ℝ] V := a • ContinuousLinearMap.id ℝ V
  exact ⟨L.locallyIntegrableOn_comp h.1,fun i ↦ (h.2 i).postcomp L⟩

variable [NormedAddCommGroup A] [NormedSpace 𝕜 A]

def derivativeGraph (D : A →L[𝕜] L2Field V) :
    Submodule 𝕜 (WithLp 1 (A × L2Field (Form V))) where
  carrier := {u | WeakGradient ⊤ (D u.fst) u.snd}
  zero_mem' := by
    change WeakGradient ⊤ (D 0) (0 : L2Field (Form V))
    rw [map_zero]
    exact WeakGradient.congr_top (WeakGradient.zero _) (Lp.coeFn_zero _ _ _).symm
      (Lp.coeFn_zero _ _ _).symm
  add_mem' {u v} hu hv := by
    change WeakGradient ⊤ (D (u.fst + v.fst)) (u.snd + v.snd : L2Field (Form V))
    rw [map_add]
    exact WeakGradient.congr_top (WeakGradient.add hu hv) (Lp.coeFn_add _ _).symm
      (Lp.coeFn_add _ _).symm
  smul_mem' a u hu := by
    change WeakGradient ⊤ (D (a • u.fst)) (a • u.snd : L2Field (Form V))
    rw [map_smul]
    exact WeakGradient.congr_top (WeakGradient.smul hu a) (Lp.coeFn_smul a _).symm
      (Lp.coeFn_smul a _).symm

theorem derivativeGraph_closed (D : A →L[𝕜] L2Field V) :
    IsClosed (derivativeGraph D : Set (WithLp 1 (A × L2Field (Form V)))) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  let f := fun z : WithLp 1 (A × L2Field (Form V)) ↦ D z.fst
  let g := fun z : WithLp 1 (A × L2Field (Form V)) ↦ z.snd
  have hf : Continuous f := D.continuous.comp (WithLp.fstL 1 𝕜 _ _).continuous
  have hg : Continuous g := (WithLp.sndL 1 𝕜 _ _).continuous
  exact Extension.Ball.Density.gradient_closed (by norm_num) (by finiteness)
    (Lp.memLp (f x)) (Lp.memLp (g x)) hu
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((hf.tendsto _).comp hx))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((hg.tendsto _).comp hx))

instance derivativeGraph_complete [CompleteSpace A] (D : A →L[𝕜] L2Field V) :
    CompleteSpace (derivativeGraph D) :=
  (derivativeGraph_closed D).isComplete.completeSpace_coe

theorem derivativeGraph_ext {D : A →L[𝕜] L2Field V} {x y : derivativeGraph D}
    (he : x.val.fst = y.val.fst) : x = y := by
  have h : WeakGradient ⊤ (D x.val.fst) x.val.snd := x.property
  have h' : WeakGradient ⊤ (D y.val.fst) y.val.snd := y.property
  rw [he] at h
  exact Subtype.ext ((WithLp.equiv _ _).injective (Prod.ext he (WeakGradient.unique_top h h')))

def nextDerivative (D : A →L[𝕜] L2Field V) :
    derivativeGraph D →L[𝕜] L2Field (Form V) :=
  (WithLp.sndL 1 𝕜 _ _).comp (derivativeGraph D).subtypeL

def previousSlot (D : A →L[𝕜] L2Field V) : derivativeGraph D →L[𝕜] A :=
  (WithLp.fstL 1 𝕜 _ _).comp (derivativeGraph D).subtypeL

theorem derivativeGraph_norm {D : A →L[𝕜] L2Field V} (x : derivativeGraph D) :
    ‖x‖ = ‖previousSlot D x‖ + ‖nextDerivative D x‖ :=
  WithLp.prod_norm_eq_of_L1 x.val

end Curvature.Elliptic
