import Curvature.Initial.BranchProducts.Continuity

/-!
# Both parts of a differentiated source row

Lemma 55.2, `st:fd069-2:branch-energy`. Work on the closed
prefix as parameter space. The derivative of the full row is
given in a strong Sobolev space. Subtract the continuous term
with the coefficient held fixed under differentiation to obtain
continuity of the term with its time derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.BranchProducts
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open PlanarMultipliers (Field Core Second secondCost)
open Horizontal.FourierDerivative (part derivative)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.Fractional (mulOp mul_ae)
open PlanarMultipliers (L2 physical)

/-- The two summands as continuous spatial L² paths. The current
values of Q and dV represent the prescribed classical time jets. -/
theorem row_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {K dK : T → Fin 2 → Field} {q p dW : T → Field} {Q dV : T → Horizontal 3}
    {σ : ℝ} (hQ : Continuous Q) (hV : Continuous dV)
    (hq : ∀ t, Represents (q t) (Q t)) (hdW : ∀ t, Represents (dW t) (dV t))
    (sq : ∀ t, ContDiff ℝ ∞ (q t))
    (hK : ∀ t i, Second (K t i)) (hk : ∀ t i, secondCost (K t i) ≤ 3 * σ)
    (ht : ∀ i y, Continuous (fun t => K t i y))
    (he : ∀ t y, dW t y = ∑ i, (K t i y * part i (q t) y + dK t i y * part i (p t) y)) :
    ∃ U V : T → L2, Continuous U ∧ Continuous V ∧ ∀ t,
      (⇑(U t) =ᵐ[volume] fun y => ∑ i, K t i y * part i (q t) y) ∧
      (⇑(V t) =ᵐ[volume] fun y => ∑ i, dK t i y * part i (p t) y) ∧
      U t + V t = Hs.physical (by norm_num : (0:ℝ) ≤ 3) (dV t) := by
  let D (i : Fin 2) (t : T) := Hs.physical (by norm_num : (0:ℝ) ≤ 3-1) (derivative 3 i (Q t))
  let u (i : Fin 2) (t : T) := mulOp (hK t i).bounded (D i t)
  let U (t : T) := ∑ i, u i t
  let V (t : T) := Hs.physical (by norm_num : (0:ℝ) ≤ 3) (dV t) - U t
  have hc : Continuous U := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hd : Continuous (D i) := (Hs.physical _).continuous.comp
      ((derivative 3 i).continuous.comp hQ)
    exact product (fun t => (hK t i).bounded)
      (fun t => (PlanarMultipliers.second_base _).trans (hk t i)) (ht i) hd
  refine ⟨U,V,hc,((Hs.physical _).continuous.comp hV).sub hc,fun t => ?_⟩
  have h₁ : ⇑(U t) =ᵐ[volume] fun y => ∑ i, K t i y * part i (q t) y := by
    have hu (i : Fin 2) : ⇑(u i t) =ᵐ[volume] fun y => K t i y * part i (q t) y := by
      have hh : ⇑(D i t) =ᵐ[volume] part i (q t) :=
        physical _ (derivative_rep i (hq t) (sq t))
      filter_upwards [hh,mul_ae (hK t i).bounded (D i t)] with y hy hm
      exact hm.trans (congrArg (K t i y * ·) hy)
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hu] with y hy
    simp only [hy]
  refine ⟨h₁,?_,add_sub_cancel ..⟩
  filter_upwards [Lp.coeFn_sub (Hs.physical (by norm_num : (0:ℝ) ≤ 3) (dV t)) (U t),
    h₁,physical (by norm_num) (hdW t)] with y hy hu hv
  change (Hs.physical (by norm_num : (0:ℝ) ≤ 3) (dV t) - U t) y = _
  rw [hy,Pi.sub_apply,hv,he,hu,Finset.sum_add_distrib,add_sub_cancel_left]

end Curvature.Initial.BranchProducts
