import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Basic

/-!
# Four contributions from the composite coefficient

Time is fixed. The derivative of the lifted graph has one
horizontal slot, a height slot and two slope slots.
-/

open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive.Expansion

open Graph (Plane Ambient)
open Graph.Coefficient (Source)
open Sobolev (axis classicalGradient directional directional_contDiff)

private def join : ℝ × Plane →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (Fin.cons u.1 u.2.ofLp)
    map_add' u v := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    map_smul' t v := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp }

def graphJet (s : ℝ) (r : Plane → ℝ) (x : Plane) :=
  pack s x (r x) (classicalGradient r x)

variable {r : Plane → ℝ} (s : ℝ) (hr : ContDiff ℝ ∞ r)

theorem graphJet_smooth (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (graphJet s r) :=
  contDiff_const.prodMk (contDiff_id.prodMk
    (join.contDiff.comp (hr.prodMk (Ordered.gradient_smooth hr))))

theorem split (i : Fin 2) (y : ℝ) (v : Plane) :
    ((0,axis i,join (y,v)) : Source) =
    (Letter.y i).dir + y • Letter.z.dir +
    v 0 • (Letter.p 0).dir + v 1 • (Letter.p 1).dir := by
  refine Prod.ext (by simp [Letter.dir]) (Prod.ext (by simp [Letter.dir]) ?_)
  apply PiLp.ext
  intro j
  change Fin.cons (α := fun _ => ℝ) y v.ofLp j = _
  fin_cases j <;> simp [Letter.dir,axis]
  rfl

include hr

theorem graphJet_derivative (i : Fin 2) (x : Plane) :
    fderiv ℝ (graphJet s r) x (axis i) =
      (Letter.y i).dir + classicalGradient r x i • Letter.z.dir +
      fderiv ℝ (classicalGradient r) x (axis i) 0 • (Letter.p 0).dir +
      fderiv ℝ (classicalGradient r) x (axis i) 1 • (Letter.p 1).dir := by
  have ha := (hr.differentiable (by simp) x).hasFDerivAt
  have hb := ((Ordered.gradient_smooth hr).differentiable (by simp) x).hasFDerivAt
  have hc := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk ((hasFDerivAt_id x).prodMk
    (join.hasFDerivAt.comp x (ha.prodMk hb)))
  exact (DFunLike.congr_fun hc.fderiv (axis i)).trans
    (split i (classicalGradient r x i) (fderiv ℝ (classicalGradient r) x (axis i)))

def composite (a : Family) (s : ℝ) (r : Plane → ℝ) (t : Term) (x : Plane) :=
  directional (t.partials.map Letter.dir) (a t.label) (graphJet s r x)

variable {a : Family} (ha : ∀ j, ContDiff ℝ ∞ (a j))
include ha

theorem composite_smooth (t : Term) : ContDiff ℝ ∞ (composite a s r t) :=
  (directional_contDiff (ha t.label) _).comp (graphJet_smooth s hr)

theorem composite_derivative (t : Term) (i : Fin 2) (x : Plane) :
    fderiv ℝ (composite a s r t) x (axis i) =
      let c (b : Letter) := composite a s r {t with partials := b :: t.partials} x
      c (.y i) + classicalGradient r x i * c .z +
        fderiv ℝ (classicalGradient r) x (axis i) 0 * c (.p 0) +
        fderiv ℝ (classicalGradient r) x (axis i) 1 * c (.p 1) := by
  let f := directional (t.partials.map Letter.dir) (a t.label)
  have hc : ContDiff ℝ ∞ f := directional_contDiff (ha _) _
  change fderiv ℝ (f ∘ graphJet s r) x (axis i) = _
  rw [fderiv_comp _ (hc.differentiable (by simp) _)
    ((graphJet_smooth s hr).differentiable (by simp) x),
    ContinuousLinearMap.comp_apply,graphJet_derivative s hr]
  simp only [map_add,map_smul,smul_eq_mul]
  rfl

end Curvature.Parabolic.Continuation.ForcingFive.Expansion
