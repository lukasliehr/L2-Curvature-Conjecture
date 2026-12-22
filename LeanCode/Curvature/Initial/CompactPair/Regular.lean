import Curvature.Initial.CompactPair.Locality
import Curvature.Initial.RowRegular.Geometry

/-!
# Continuity of the uncut double divergence

Take radial extensions in both angles. Smoothness is needed only
at the original points, where strict transversality excludes the
singular denominators. A spatial partial derivative of a joint
smooth extension is again jointly smooth there.
-/

open Filter MeasureTheory Metric Set
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

open Coercivity (radial)
open RowFields (regular)
open Double (multiple)
abbrev Triple := Ambient × Ambient × Ambient

def radialPair {E : Type*} (A : Sphere → Sphere → Ambient → E) (p : Triple) :=
  A (radial p.2.1) (radial p.2.2) p.1

variable {x : Ambient} {w z : Sphere}

private theorem spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Triple} {A : Triple → E} (h : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (fun t : Triple => fderiv ℝ (fun y => A (y,t.2)) t.1) p := by
  apply ContDiffAt.fderiv (f := fun t : Triple => fun y => A (y,t.2))
    (g := Prod.fst) _ contDiffAt_fst (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact h.comp (f := fun t : Triple × Ambient => (t.2,t.1.2)) (p,p.1)
    (contDiffAt_snd.prodMk contDiffAt_fst.snd)

private theorem div_smooth {A : Sphere → Sphere → Ambient → Ambient}
    (h : ContDiffAt ℝ ∞ (radialPair A) (x,w.val,z.val)) :
    ContDiffAt ℝ ∞ (radialPair (fun w z => P.G.metric.div (A w z))) (x,w.val,z.val) := by
  have hc : ContDiffAt ℝ ∞ (fun t : Triple => P.G.metric.Γ t.1) (x,w.val,z.val) :=
    ((SelectedTheta.christoffel (regular P)).comp contDiff_fst).contDiffAt
  have hd := spatial h
  unfold radialPair Double.Metric.div
  refine ContDiffAt.sum fun i _ => ?_
  have hi := contDiffAt_const (𝕜 := ℝ) (c := RicciCoordinates.axis i)
    (n := ∞) (x := ((x,w.val,z.val) : Triple))
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _
    ((hd.clm_apply hi).add ((hc.clm_apply hi).clm_apply h))

private theorem adj_smooth {A : Sphere → Sphere → Ambient → Ambient}
    {B : Sphere → Sphere → Ambient → ℂ}
    (h : ContDiffAt ℝ ∞ (radialPair A) (x,w.val,z.val))
    (hb : ContDiffAt ℝ ∞ (radialPair B) (x,w.val,z.val)) :
    ContDiffAt ℝ ∞ (radialPair (fun w z => P.G.metric.complexDiv
      (multiple (B w z) (A w z)))) (x,w.val,z.val) := by
  have hr := div_smooth P (A := fun w z => (multiple (B w z) (A w z)).1)
    ((Complex.reCLM.contDiff.contDiffAt.comp _ hb).smul h)
  have hi := div_smooth P (A := fun w z => (multiple (B w z) (A w z)).2)
    ((Complex.imCLM.contDiff.contDiffAt.comp _ hb).smul h)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hr.prodMk hi)

private theorem vectors (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap) (x : Ambient) :
    ContDiffAt ℝ ∞ (radialPair (first P.G)) (x,w.val,z.val) ∧
    ContDiffAt ℝ ∞ (radialPair (second P.G)) (x,w.val,z.val) := by
  let L : Triple → Ambient × Ambient := fun p => (p.1,p.2.1)
  let R : Triple → Ambient × Ambient := fun p => (p.1,p.2.2)
  have hL : ContDiffAt ℝ ∞ L (x,w.val,z.val) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hR : ContDiffAt ℝ ∞ R (x,w.val,z.val) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hn := (SelectedCartesian.radial_N (regular P) w x).comp (f := L) _ hL
  have hm := (SelectedCartesian.radial_N (regular P) z x).comp (f := R) _ hR
  have ha := (SelectedCartesian.radial_a (regular P) w x).comp (f := L) _ hL
  have hb := (SelectedCartesian.radial_a (regular P) z x).comp (f := R) _ hR
  have hg := (SelectedCartesian.radial_metric (regular P) w x).comp (f := L) _ hL
  have hs := (hg.clm_apply hn).clm_apply hm
  have hh : ContDiffAt ℝ ∞ (radialPair P.G.h) (x,w.val,z.val) := contDiffAt_const.sub (hs.pow 2)
  have hp : radialPair P.G.h (x,w.val,z.val) ≠ 0 := by
    simpa only [radialPair,Coercivity.radial_unit] using (P.h_pos hw hz x).ne'
  exact ⟨(hb.div hh hp).smul (hm.sub (hs.smul hn)),
    (ha.div hh hp).smul (hn.sub (hs.smul hm))⟩

theorem smooth_adjoint (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap) (x : Ambient) :
    ContDiffAt ℝ ∞ (radialPair (fun w z y => adjoint P y w z)) (x,w.val,z.val) := by
  have hb := (AngularIncrement.smooth_extend P.b_smooth x w).comp
    (f := fun p : Triple => (p.1,p.2.1)) (x,w.val,z.val)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hc := (AngularIncrement.smooth_extend P.c_smooth x z).comp
    (f := fun p : Triple => (p.1,p.2.2)) (x,w.val,z.val)
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have hm : ContDiffAt ℝ ∞ (radialPair (fun w z y => amplitude P y w z)) (x,w.val,z.val) :=
    hb.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ hc)
  obtain ⟨h₁,h₂⟩ := vectors P hw hz x
  exact adj_smooth P h₂ (adj_smooth P h₁ hm)

theorem continuous_adjoint :
    ContinuousOn (fun p : Domain => adjoint P p.1 p.2.1 p.2.2) (region P) := by
  let f : Domain → Triple := fun p => (p.1,p.2.1.val,p.2.2.val)
  have hf : Continuous f := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  intro p hp
  have hc := (smooth_adjoint P hp.2.1 hp.2.2 p.1).continuousAt.comp
    (f := f) (hf.continuousAt (x := p))
  simpa only [Function.comp_def,radialPair,f,Coercivity.radial_unit] using hc.continuousWithinAt

end Curvature.Initial.CompactPair
