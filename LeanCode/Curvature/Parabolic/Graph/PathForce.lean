import Curvature.Parabolic.Graph.Reduction
import Curvature.Parabolic.Coefficients.Forcing
import Curvature.Parabolic.SmoothGraph.Substitute

/-!
# Smooth dependence of the nonlinear forcing

The family uses one exterior disk for joint smoothness. Since
the exterior constant is zero, the resulting substitution agrees
with the one based at the shifted disk of the original radius.
Only the latter enters the quantitative estimates.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.PathForce
open Sobolev (Domain Hs)
open Energy (μ Times realZero realEquation Square)
open Coefficients (lap trace5 Q applyTime embedTime matrixH scalarH Packed)
open Sobolev.Product (H4)
open SmoothGraph (Curve join joinL clock)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 145000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} (hT : 0 < T)
    (v : E → H 6) (A : Y →L[ℝ] Curve T (H 5)) (L : Y →L[ℝ] Square T (H 6))
    (G : (E × ℝ) × H4 Composition.Z → H4 Packed)
    {P : Set E} (ho : IsOpen P) (hv : ContDiffOn ℝ ∞ v P)
    (hg : ContDiffOn ℝ ∞ G ((P ×ˢ univ) ×ˢ univ))

def pathAt (p : E) (w : Y) : Curve T (H 5) :=
  ContinuousMap.const (Times T) (trace5 (v p)) + A w

include hv in
theorem pathAt_smooth :
    ContDiffOn ℝ ∞ (fun z : E × Y => pathAt v A z.1 z.2) (P ×ˢ univ) := by
  have h := (trace5.contDiff.comp_contDiffOn hv).comp
    (contDiffOn_fst (s := P ×ˢ (univ : Set Y))) (fun _ hz => hz.1)
  exact ((ContinuousLinearMap.const ℝ (Times T) : H 5 →L[ℝ] Curve T (H 5)).contDiff.comp_contDiffOn
    h).add (A.contDiff.comp_contDiffOn contDiffOn_snd)

def inputPath (p : E) (w : Y) : Curve T ((E × ℝ) × H4 Composition.Z) :=
  join (join (ContinuousMap.const _ p) (clock T))
    (Q.compLeftContinuous ℝ (Times T) (pathAt v A p w))

include hv in
theorem inputPath_smooth :
    ContDiffOn ℝ ∞ (fun z : E × Y => inputPath v A z.1 z.2) (P ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun z : E × Y =>
      ContinuousMap.const (Times T) z.1) (P ×ˢ univ) :=
    (ContinuousLinearMap.const ℝ (Times T) : E →L[ℝ] Curve T (E)).contDiff.comp_contDiffOn
      contDiffOn_fst
  exact (joinL (F := E × ℝ) (G := H4 Composition.Z) (T := T)).contDiff.comp_contDiffOn
    (((joinL (F := E) (G := ℝ) (T := T)).contDiff.comp_contDiffOn
    (h.prodMk (contDiffOn_const (c := clock T)))).prodMk
      ((Q.compLeftContinuous ℝ (Times T)).contDiff.comp_contDiffOn (pathAt_smooth v A hv)))

def coeffPath (p : E) (w : Y) : Curve T (H4 Packed) :=
  SmoothGraph.lift G (inputPath v A p w)

include hv ho hg in
theorem coeffPath_smooth :
    ContDiffOn ℝ ∞ (fun z : E × Y => coeffPath v A G z.1 z.2) (P ×ˢ univ) :=
  SmoothGraph.smooth_lift (inputPath_smooth v A hv)
    ((ho.prod isOpen_univ).prod isOpen_univ) hg
    fun _ hz _ => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩

section

variable {V M U B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Δ : V →L[ℝ] U) (m : B →L[ℝ] M) (b : B →L[ℝ] U)
    (D : M →L[ℝ] V →L[ℝ] U)
    (u : E → V) (q : Y →L[ℝ] Square T V) (c : E → Y → Curve T B)

def combine (p : E) (w : Y) : Square T U :=
  Lp.const 2 (μ T) (Δ (u p)) +
    applyTime hT D (m.compLeftContinuous ℝ (Times T) (c p w))
      (Lp.const 2 (μ T) (u p) + q w) +
    embedTime hT (b.compLeftContinuous ℝ (Times T) (c p w))

theorem combine_smooth (hu : ContDiffOn ℝ ∞ u P)
    (hc : ContDiffOn ℝ ∞ (fun z : E × Y => c z.1 z.2) (P ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : E × Y => combine hT Δ m b D u q c z.1 z.2) (P ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun z : E × Y => u z.1) (P ×ˢ univ) :=
    hu.comp contDiffOn_fst fun _ hz => hz.1
  have ha := (m.compLeftContinuous ℝ (Times T)).contDiff.comp_contDiffOn hc
  have hb := (b.compLeftContinuous ℝ (Times T)).contDiff.comp_contDiffOn hc
  have hD := (Lp.constL 2 (μ T) ℝ).contDiff.comp_contDiffOn
    (Δ.contDiff.comp_contDiffOn h)
  have hL : ContDiffOn ℝ ∞ (fun z : E × Y => q z.2) (P ×ˢ univ) :=
    q.contDiff.comp_contDiffOn contDiffOn_snd
  have hi := ((Lp.constL 2 (μ T) ℝ).contDiff.comp_contDiffOn h).add hL
  exact (hD.add (((applyTime hT D).contDiff.comp_contDiffOn ha).clm_apply hi)).add
    ((embedTime (E := U) hT).contDiff.comp_contDiffOn hb)

end

def force := combine hT lap matrixH scalarH principal v L (coeffPath v A G)

include hv ho hg in
theorem force_smooth :
    ContDiffOn ℝ ∞ (fun z : E × Y => force hT v A L G z.1 z.2) (P ×ˢ univ) :=
  combine_smooth hT lap matrixH scalarH principal v L (coeffPath v A G)
    hv (coeffPath_smooth v A G ho hv hg)

end Curvature.Parabolic.Graph.PathForce
