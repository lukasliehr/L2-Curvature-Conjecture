import Curvature.Graph.Rectangle
import Curvature.Calculus.Implicit
import Curvature.Graph.Heights.Basic

/-!
# Identifying a continuous branch with the local implicit graph

The last step of `st:fd030-3:heights` only uses convergence at the
base point. Passing from the sum norm on the original domain to
the product with the translation parameter preserves the derivative
in the unknown exactly.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.Heights.Implicit

open Rectangle (Domain pair Dy)

variable {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Domain E → V} {s : ℝ} {u : E}
    {G : (ℝ × X) × E → V} {w : ℝ × X → E}

theorem unknown_derivative (hF : ContDiffAt ℝ ∞ F (pair s u))
    (hG : ContDiffAt ℝ ∞ G ((s,0),u))
    (he : ∀ᶠ y in 𝓝 u, G ((s,0),y) = F (pair s y)) :
    (fderiv ℝ G ((s,0),u)).comp (ContinuousLinearMap.inr ℝ (ℝ × X) E) = Dy F s u := by
  have ha := ((hG.differentiableAt (by simp)).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (s,(0:X)) u)).fderiv
  have hb := ((hF.differentiableAt (by simp)).hasFDerivAt.comp u
    (Hilbert.ImplicitBall.vertical_derivative s u)).fderiv
  have hh : G ∘ Prod.mk (s,(0:X)) =ᶠ[𝓝 u] F ∘ pair s := he
  exact ha.symm.trans (hh.fderiv_eq.trans hb)

variable [CompleteSpace E] [CompleteSpace V]

theorem smooth_of_zero [CompleteSpace P] {H : P × E → V} {f : P → E} {t : P}
    (hH : ContDiffAt ℝ ∞ H (t,u))
    (hi : ((fderiv ℝ H (t,u)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible)
    (hz : H (t,u) = 0) (hf : Tendsto f (𝓝 t) (𝓝 u))
    (he : ∀ᶠ p in 𝓝 t, H (p,f p) = 0) : ContDiffAt ℝ ∞ f t := by
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have ht : Tendsto (fun p => (p,f p)) (𝓝 t) (𝓝 (t,u)) := tendsto_id.prodMk_nhds hf
  refine (hH.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  filter_upwards [he,ht.eventually (hH.eventually_apply_eq_iff_implicitFunction hn hi)]
    with p hp hp'
  exact (hp'.mp (hp.trans hz.symm)).symm

theorem local_solution (hF : ContDiffAt ℝ ∞ F (pair s u)) (hi : (Dy F s u).IsInvertible)
    (hz : F (pair s u) = 0) (hG : ContDiffAt ℝ ∞ G ((s,0),u))
    (he : ∀ᶠ y in 𝓝 u, G ((s,0),y) = F (pair s y))
    (hw : Tendsto w (𝓝 (s,0)) (𝓝 u)) (hr : ∀ᶠ p in 𝓝 (s,0), G (p,w p) = 0) :
    ContDiffAt ℝ ∞ w (s,0) :=
  smooth_of_zero hG (by rw [unknown_derivative hF hG he]; exact hi)
    (he.self_of_nhds.trans hz) hw hr

theorem branch {U : Set (Domain E)} {J : Set ℝ} {v : ℝ → E}
    (hU : IsOpen U) (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F U) (hv : ContinuousOn v J)
    (hin : ∀ t ∈ J, pair t (v t) ∈ U) (hz : ∀ t ∈ J, F (pair t (v t)) = 0)
    (hi : ∀ t ∈ J, (Dy F t (v t)).IsInvertible) :
    ContDiffOn ℝ ∞ v J := by
  let L := (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ E).symm.toContinuousLinearMap
  refine hJ.contDiffOn_iff.mpr fun t ht => ?_
  have h := hF.contDiffAt (hU.mem_nhds (hin t ht))
  have hs : ContDiffAt ℝ ∞ (F ∘ L) (t,v t) := h.comp (t,v t) L.contDiff.contDiffAt
  have hD : fderiv ℝ (F ∘ L) (t,v t) = (fderiv ℝ F (pair t (v t))).comp L :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp (t,v t) L.hasFDerivAt).fderiv
  refine smooth_of_zero hs ?_ (hz t ht) (hv.continuousAt (hJ.mem_nhds ht))
    (eventually_of_mem (hJ.mem_nhds ht) hz)
  rw [hD]
  exact hi t ht

omit [CompleteSpace E] in
theorem evaluate (L : E →L[ℝ] ℝ) {a : X} {value : ℝ × X → ℝ}
    (hw : ContDiffAt ℝ ∞ w (s,0))
    (he : ∀ᶠ p : ℝ × X in 𝓝 (s,0), L (w p) = value (p.1,a+p.2)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X => p.1 + value p) (s,a) := by
  let move := fun p : ℝ × X => (p.1,p.2-a)
  have hc : ContDiff ℝ ∞ move := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have h₀ : move (s,a) = (s,0) := by simp [move]
  have hs : ContDiffAt ℝ ∞ w (move (s,a)) := h₀.symm ▸ hw
  refine contDiffAt_fst.add (((L.contDiff.contDiffAt.comp _ hs).comp (s,a)
    hc.contDiffAt).congr_of_eventuallyEq ?_)
  have ht : Tendsto move (𝓝 (s,a)) (𝓝 (s,0)) := h₀ ▸ hc.continuous.continuousAt
  filter_upwards [ht.eventually he] with p hp
  simpa only [Function.comp_apply,move,add_sub_cancel,add_sub_cancel_left,Prod.mk.eta] using hp.symm

/-- Evaluate only after identifying the solution germ, so that the
parameter action itself only needs continuity at the base point. -/
theorem translated {v : ℝ → E} {a : X} {value : ℝ × X → ℝ}
    (T : X → E → E) (L : E →L[ℝ] ℝ)
    (hF : ContDiffAt ℝ ∞ F (pair s (v s))) (hi : (Dy F s (v s)).IsInvertible)
    (hz : F (pair s (v s)) = 0) (hG : ContDiffAt ℝ ∞ G ((s,0),v s))
    (he : ∀ᶠ u in 𝓝 (v s), G ((s,0),u) = F (pair s u))
    (hr : ∀ᶠ z : ℝ × X in 𝓝 (s,0), G (z,T z.2 (v z.1)) = 0)
    (hw : ContinuousAt (fun z : ℝ × X => T z.2 (v z.1)) (s,0)) (ht : T 0 (v s) = v s)
    (hv : ∀ᶠ z : ℝ × X in 𝓝 (s,0), L (T z.2 (v z.1)) = value (z.1,a+z.2)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => z.1 + value z) (s,a) := by
  let W := fun z : ℝ × X => T z.2 (v z.1)
  have hc : ContinuousAt W (s,0) := hw
  have hh : W (s,0) = v s := ht
  have hlim : Tendsto W (𝓝 (s,0)) (𝓝 (v s)) := by
    conv_rhs => rw [← hh]
    exact hc.tendsto
  exact evaluate L (local_solution hF hi hz hG he hlim hr) hv

end Curvature.Graph.Heights.Implicit
