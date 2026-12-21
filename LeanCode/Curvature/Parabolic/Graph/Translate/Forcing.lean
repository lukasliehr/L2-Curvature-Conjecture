import Curvature.Parabolic.Graph.Translate
import Curvature.Parabolic.Coefficients.Forcing

/-!
# Covariance of the nonlinear graph forcing

Only the physical coordinates of the coefficient fields are
translated. At almost every time, the lift, equation and two
applications of the principal product all use one spatial shift.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Translate
open Sobolev (Domain Hs)
open Energy (μ Times realZero realEquation Square velocity path lift)
open Translation (energy fields energy_norm lower_comm partial_comm value)
open Coefficients (lap trace5 Q path5 path5_apply lift6 lift6_ae)
local notation "X" => Domain 2
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 130000
attribute [local instance 2000] HeatInverse.normedZero

variable {T : ℝ} {hT : 0 < T}

theorem shift5 (h : X) (w : realZero hT 4 2) (t : Times T) :
    path5 (shifted h w) t = realTranslate 5 h ℝ (path5 w t) := by
  exact (path5_apply _ _).trans ((lower_comm (by norm_num : (5:ℝ) ≤ 4+1) h
    (path w.val t)).trans (congrArg (realTranslate 5 h ℝ) (path5_apply w t).symm))

theorem shift6 (h : X) (w : realZero hT 4 2) :
    ∀ᵐ r ∂μ T, lift6 (shifted h w) r = realTranslate 6 h ℝ (lift6 w r) := by
  filter_upwards [lift6_ae (shifted h w),lift6_ae w,(fields h w.val).2.1]
    with r hl hv he
  let L := realLower (by norm_num : (6:ℝ) ≤ 4+2) 2 ℝ
  exact hl.trans ((congrArg L he).trans
    ((lower_comm (by norm_num : (6:ℝ) ≤ 4+2) h (lift w.val r)).trans
      (congrArg (realTranslate 6 h ℝ) hv.symm)))

theorem trace_shift (h : X) (v : H 6) (w : realZero hT 4 2) (t : Times T) :
    trace5 (realTranslate 6 h ℝ v) + path5 (shifted h w) t =
      realTranslate 5 h ℝ (trace5 v + path5 w t) := by
  exact (congrArg₂ (· + ·) (lower_comm (by norm_num : (5:ℝ) ≤ 6) h v) (shift5 h w t)).trans
    (map_add (realTranslate 5 h ℝ) _ _).symm

theorem lap_shift (h : X) (v : H 6) :
    lap (realTranslate 6 h ℝ v) = realTranslate 4 h ℝ (lap v) := by
  rw [lap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,lower_comm,laplace]

variable {a a' : Coefficients.Domain → Mat} {b b' : Coefficients.Domain → ℝ}
    {y y' : X} {r : ℝ}
    (D : Coefficients.Data a b y r) (D' : Coefficients.Data a' b' y' r)
    (h : X)
    (ha : ∀ t x z, a' (t,x,z) = a (t,x+h,z))
    (hb : ∀ t x z, b' (t,x,z) = b (t,x+h,z))

include ha in
theorem matrix (v : H 6) (w : realZero hT 4 2) (t : Times T) (x : X) :
    rep (D'.aPath (realTranslate 6 h ℝ v) (shifted h w) t) x =
      rep (D.aPath v w t) (x+h) := by
  have hj := congrArg (fun u => rep (Q u) x) (trace_shift h v w t)
  exact (D'.aPath_apply _ _ _ _).trans ((ha _ _ _).trans
    ((congrArg (fun z => a (t.val,x+h,z)) (hj.trans (jet_value (by norm_num : (4:ℝ)+1 ≤ 5) h _ x))).trans
      (D.aPath_apply _ _ _ _).symm))

include hb in
theorem scalar (v : H 6) (w : realZero hT 4 2) (t : Times T) :
    D'.bPath (realTranslate 6 h ℝ v) (shifted h w) t =
      realTranslate 4 h ℝ (D.bPath v w t) := by
  refine Translation.ext (by norm_num) _ _ fun x => ?_
  change rep (D'.bPath _ _ _) x = rep (realTranslate 4 h ℝ (D.bPath v w t)) x
  have hj := congrArg (fun u => rep (Q u) x) (trace_shift h v w t)
  exact (D'.bPath_apply _ _ _ _).trans ((hb _ _ _).trans
    ((congrArg (fun z => b (t.val,x+h,z)) (hj.trans (jet_value (by norm_num : (4:ℝ)+1 ≤ 5) h _ x))).trans
      ((D.bPath_apply _ _ _ _).symm.trans (value (by norm_num) _ _ _).symm)))

include ha hb in
theorem forcing (v : H 6) (w : realZero hT 4 2) :
    ∀ᵐ s ∂μ T, D'.forcing (realTranslate 6 h ℝ v) (shifted h w) s =
      realTranslate 4 h ℝ (D.forcing v w s) := by
  filter_upwards [Coefficients.ae_time T,
    shift6 h w,D.forcing_ae_paths v w,D'.forcing_ae_paths (realTranslate 6 h ℝ v) (shifted h w)]
    with s hs hl hf hg
  have ht := hs
  let t : Times T := ⟨s,ht⟩
  let L := realTranslate 4 h ℝ
  have he : realTranslate 6 h ℝ v + lift6 (shifted h w) s =
      realTranslate 6 h ℝ (v + lift6 w s) :=
    (congrArg (realTranslate 6 h ℝ v + ·) hl).trans (map_add _ _ _).symm
  have hd := (congrArg (principal (D'.aPath (realTranslate 6 h ℝ v) (shifted h w) t)) he).trans
    (principal_shift h _ _ (matrix D D' h ha v w t) _)
  have hc := (congrArg₂ (· + ·) (lap_shift h v) hd).trans (map_add L _ _).symm
  exact (hg ht).trans ((congrArg₂ (· + ·) hc (scalar D D' h hb v w t)).trans
    ((map_add L _ _).symm.trans (congrArg L (hf ht).symm)))

include ha hb in
theorem heat (v : H 6) {w : realZero hT 4 2} (hw : realEquation w.val (D.forcing v w)) :
    realEquation (shifted h w).val (D'.forcing (realTranslate 6 h ℝ v) (shifted h w)) :=
  equation h hw (forcing D D' h ha hb v w)

end Curvature.Parabolic.Graph.Translate
