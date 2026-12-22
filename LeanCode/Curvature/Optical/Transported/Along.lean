import Curvature.Geometry.ManifoldMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiation along a chart up to the boundary

The coordinate covariant derivative for `st:fm113-1:transported-connection`
uses the derivative within the full parameter set. Torsion and metric
compatibility only use the metric germ at the image point. The parameter
set can be open or a closed slab.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Transported.Along

open Chart (Lin Form koszul)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def tangent (s : Set P) (F : P → E) (v z : P) := fderivWithin ℝ F s z v

def cov (s : Set P) (F : P → E) (Γ : E → Lin E (Lin E E)) (v : P) (Y : P → E) (z : P) :=
  fderivWithin ℝ Y s z v + Γ (F z) (tangent s F v z) (Y z)

/-- The chart formula for the ambient connection, at one specified parameter point. -/
structure At (s : Set P) (t : Set E) (F : P → E) (g : E → Form E)
    (Γ : E → Lin E (Lin E E)) (z : P) : Prop where
  src : UniqueDiffOn ℝ s
  tgt : UniqueDiffOn ℝ t
  mem : z ∈ s
  acc : z ∈ closure (interior s)
  maps : MapsTo F s t
  chart : ContDiffWithinAt ℝ ∞ F s z
  metric : DifferentiableWithinAt ℝ g t (F z)
  symmetric : ∀ᶠ p in 𝓝[t] (F z), ∀ u v : E, g p u v = g p v u
  inverse : (g (F z)).IsInvertible
  connection : ∀ u v, Γ (F z) u v = (g (F z)).inverse (koszul (fderivWithin ℝ g t (F z)) u v)

namespace At

variable {s : Set P} {t : Set E} {F : P → E} {g : E → Form E}
    {Γ : E → Lin E (Lin E E)} {z : P} (h : At s t F g Γ z)

include h

theorem symm (u v : E) : g (F z) u v = g (F z) v u :=
  h.symmetric.self_of_nhdsWithin (h.maps h.mem) u v

theorem dg_symm (u v w : E) :
    fderivWithin ℝ g t (F z) u v w = fderivWithin ℝ g t (F z) u w v := by
  let L : Lin (Form E) (Form E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : g =ᶠ[𝓝[t] (F z)] L ∘ g := by
    filter_upwards [h.symmetric] with p hp
    exact ContinuousLinearMap.ext fun i => ContinuousLinearMap.ext fun j => hp i j
  have hD : fderivWithin ℝ g t (F z) = L.comp (fderivWithin ℝ g t (F z)) :=
    (he.fderivWithin_eq (he.eq_of_nhdsWithin (h.maps h.mem))).trans
      ((L.hasFDerivAt.comp_hasFDerivWithinAt (F z) h.metric.hasFDerivWithinAt).fderivWithin
        (h.tgt _ (h.maps h.mem)))
  exact congrArg (fun A : Lin E (Form E) => A u v w) hD

theorem lower (u v w : E) :
    g (F z) (Γ (F z) u v) w = (1/2:ℝ) * (fderivWithin ℝ g t (F z) u v w +
      fderivWithin ℝ g t (F z) v u w - fderivWithin ℝ g t (F z) w u v) := by
  rw [h.connection,h.inverse.self_apply_inverse,Chart.koszul_apply]

theorem Γ_symm (u v : E) : Γ (F z) u v = Γ (F z) v u := by
  apply h.inverse.injective
  ext w
  rw [h.lower,h.lower,h.dg_symm w u v,add_comm]

theorem metric_deriv (u v w : E) :
    fderivWithin ℝ g t (F z) u v w =
      g (F z) (Γ (F z) u v) w + g (F z) v (Γ (F z) u w) := by
  rw [h.symm v,h.lower,h.lower,h.dg_symm u w v]
  ring

theorem df : DifferentiableWithinAt ℝ F s z := h.chart.differentiableWithinAt (by simp)

theorem df₂ : DifferentiableWithinAt ℝ (fderivWithin ℝ F s) s z :=
  (h.chart.fderivWithin_right h.src (m := ∞) (by simp) h.mem).differentiableWithinAt (by simp)

theorem tangent_diff (v : P) : DifferentiableWithinAt ℝ (tangent s F v) s z :=
  h.df₂.clm_apply (differentiableWithinAt_const v)

theorem torsion (u v : P) :
    cov s F Γ u (tangent s F v) z = cov s F Γ v (tangent s F u) z := by
  have he := h.chart.isSymmSndFDerivWithinAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) h.src h.acc h.mem
  rw [cov,cov,h.Γ_symm]
  apply congrArg (· + _)
  unfold tangent
  rw [fderivWithin_clm_apply (h.src z h.mem) h.df₂ (differentiableWithinAt_const v),
      fderivWithin_clm_apply (h.src z h.mem) h.df₂ (differentiableWithinAt_const u)]
  simp only [fderivWithin_const_apply,add_apply,ContinuousLinearMap.comp_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply,he.eq u v]

theorem pairing (v : P) {Y Z : P → E} (hY : DifferentiableWithinAt ℝ Y s z)
    (hZ : DifferentiableWithinAt ℝ Z s z) :
    fderivWithin ℝ (fun y => g (F y) (Y y) (Z y)) s z v =
      g (F z) (cov s F Γ v Y z) (Z z) + g (F z) (Y z) (cov s F Γ v Z z) := by
  have hg := h.metric.comp z h.df h.maps
  change fderivWithin ℝ (fun y => (g ∘ F) y (Y y) (Z y)) s z v = _
  rw [fderivWithin_clm_apply (h.src z h.mem) (hg.clm_apply hY) hZ,
      fderivWithin_clm_apply (h.src z h.mem) hg hY,
      fderivWithin_comp z h.metric h.df h.maps (h.src z h.mem)]
  simp only [cov,tangent,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,h.metric_deriv,map_add]
  ring

theorem scaled {n : P → ℝ} {L : E → E} (hn : DifferentiableWithinAt ℝ n s z)
    (hL : DifferentiableWithinAt ℝ L t (F z)) {τ : P}
    (ht : tangent s F τ =ᶠ[𝓝[s] z] fun y => n y • L (F y)) (v : P) :
    cov s F Γ τ (tangent s F v) z =
      fderivWithin ℝ n s z v • L (F z) +
        n z • (fderivWithin ℝ L t (F z) (tangent s F v z) +
          Γ (F z) (tangent s F v z) (L (F z))) := by
  have hv := ht.eq_of_nhdsWithin h.mem
  rw [h.torsion,cov,ht.fderivWithin_eq hv,hv]
  change fderivWithin ℝ (fun y => n y • (L ∘ F) y) s z v + _ = _
  rw [
    fderivWithin_fun_smul (h.src z h.mem) hn (hL.comp z h.df h.maps),
    fderivWithin_comp z hL h.df h.maps (h.src z h.mem)]
  simp only [tangent,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,Function.comp_apply,map_smul,smul_add]
  abel

theorem pairing_symm (τ v w : P)
    (hv : (fun y => g (F y) (tangent s F τ y) (tangent s F v y)) =ᶠ[𝓝[s] z] fun _ => 0)
    (hw : (fun y => g (F y) (tangent s F τ y) (tangent s F w y)) =ᶠ[𝓝[s] z] fun _ => 0) :
    g (F z) (cov s F Γ τ (tangent s F v) z) (tangent s F w z) =
      g (F z) (cov s F Γ τ (tangent s F w) z) (tangent s F v z) := by
  have h₁ := h.pairing v (h.tangent_diff τ) (h.tangent_diff w)
  have h₂ := h.pairing w (h.tangent_diff τ) (h.tangent_diff v)
  rw [hw.fderivWithin_eq (hw.eq_of_nhdsWithin h.mem),fderivWithin_const_apply,zero_apply,
      h.torsion v τ,h.torsion v w] at h₁
  rw [hv.fderivWithin_eq (hv.eq_of_nhdsWithin h.mem),fderivWithin_const_apply,zero_apply,
      h.torsion w τ] at h₂
  exact add_right_cancel (h₁.symm.trans h₂)

end At
end Curvature.Optical.Transported.Along
