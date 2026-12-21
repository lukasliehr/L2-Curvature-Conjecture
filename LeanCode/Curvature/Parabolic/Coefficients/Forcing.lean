import Curvature.Parabolic.Coefficients.PairPath

/-!
# The forcing in the graph fixed point equation

Proposition `sc:parabolic:geometric-reduction`. Coefficients use the
path on the entire closed time interval. The identity for the resulting
square integrable field holds almost everywhere in the open interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero)
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 95000
attribute [local instance 2000] HeatInverse.normedZero

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r T : ℝ} {hT : 0 < T}

private theorem fields_ae {A V U : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hT : 0 < T) (B : A →L[ℝ] V →L[ℝ] U)
    (u : U) (v : V) (w : Square T V) (p : C(Times T,A)) (q : C(Times T,U)) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T,
      (Lp.const 2 (μ T) u + applyTime hT B p (Lp.const 2 (μ T) v + w) + embedTime hT q) t =
        u + B (p ⟨t,ht⟩) (v + w t) + q ⟨t,ht⟩ := by
  let c := Lp.const 2 (μ T) v
  let d := Lp.const 2 (μ T) u
  let l := applyTime hT B p (c + w)
  filter_upwards [Lp.coeFn_add (d + l) (embedTime hT q),Lp.coeFn_add d l,
    Lp.coeFn_const 2 (μ T) u,applyTime_ae hT B p (c + w),
    Lp.coeFn_add c w,Lp.coeFn_const 2 (μ T) v,embedTime_ae hT q]
    with t ha hd hD hA hv hV hB ht
  change (d + l + embedTime hT q) t = _
  rw [ha,Pi.add_apply,hd,Pi.add_apply]
  dsimp only [d,l]
  rw [hD,hA ht,hB ht,hv,Pi.add_apply]
  dsimp only [c]
  rw [hV]
  rfl

namespace Data

def forcing (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) : Square T (H 4) :=
  Lp.const 2 (μ T) (lap v) +
    applyTime hT principal (h.aPath v w) (Lp.const 2 (μ T) v + lift6 (hT := hT) w) +
    embedTime hT (h.bPath v w)

theorem forcing_ae_paths (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, h.forcing v w t =
      lap v + principal (h.aPath v w ⟨t,ht⟩) (v + lift6 (hT := hT) w t) +
      h.bPath v w ⟨t,ht⟩ :=
  fields_ae hT principal (lap v) v (lift6 (hT := hT) w) (h.aPath v w) (h.bPath v w)

theorem forcing_ae (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, h.forcing v w t =
      lap v + principal (matrixH (h.subst t (Q (trace5 v + path5 (hT := hT) w ⟨t,ht⟩)))) (v + lift6 (hT := hT) w t) +
      scalarH (h.subst t (Q (trace5 v + path5 (hT := hT) w ⟨t,ht⟩))) := by
  filter_upwards [h.forcing_ae_paths v w] with t he ht
  have hh := h.pairPath_apply v w ⟨t,ht⟩
  have ha := (h.aPath_eq v w ⟨t,ht⟩).trans (congrArg matrixH hh)
  have hb := (h.bPath_eq v w ⟨t,ht⟩).trans (congrArg scalarH hh)
  exact (he ht).trans (congrArg₂ (· + ·)
    (congrArg (fun A => lap v + principal A (v + lift6 (hT := hT) w t)) ha) hb)

end Data
end Curvature.Parabolic.Coefficients
