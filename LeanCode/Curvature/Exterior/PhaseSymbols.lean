import Curvature.Exterior.Momentum.Equation
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Velocity and force jets of the exterior phase

Step 1 of `st:a16-exterior:phase`. Restrict the full derivative to
either Euclidean coordinate summand, with no change in the constant.
In the spatial summand the derivative of the flat Hamiltonian is zero
on the entire open set of nonzero momenta.
-/

open Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.PhaseSymbols

open Angular (Space)
open ScaledPhase (Pair)
open Optical.NormalData (column column_norm column_apply)
open Optical.JetProducts (jet derivative)

def spatial : Space →L[ℝ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ Space Space)

def momentum : Space →L[ℝ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ Space Space)

def restrict (e : Space →L[ℝ] Pair) : (Pair →L[ℝ] ℝ) →L[ℝ] Space :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Space Pair ℝ).flip e)

theorem restrict_le {e : Space →L[ℝ] Pair} (he : ∀ v, ‖e v‖ = ‖v‖) (T : Pair →L[ℝ] ℝ) :
    ‖restrict e T‖ ≤ ‖T‖ := by
  change ‖column (T.comp e)‖ ≤ _
  rw [column_norm]
  exact (T.comp e).opNorm_le_bound (norm_nonneg _) fun v =>
    (T.le_opNorm (e v)).trans_eq (by rw [he])

variable {Λ R R₀ S s : ℝ} {d : ScaledPhase Λ R R₀ S} {z : Pair}

theorem flat_zero (hz : z.snd ≠ 0) (v : Space) :
    fderiv ℝ (fun y : Pair => ‖y.snd‖) z (spatial v) = 0 := by
  let L := WithLp.sndL 2 ℝ Space Space
  have hn : ContDiffAt ℝ ∞ (norm : Space → ℝ) (L z) := contDiffAt_id.norm ℝ hz
  change fderiv ℝ (norm ∘ L) z (spatial v) = 0
  rw [((hn.differentiableAt (by simp)).hasFDerivAt.comp z L.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, show L (spatial v) = 0 from rfl, map_zero]

theorem velocity_eq (hs : s ∈ d.J) (hz : z.snd ≠ 0) :
    d.velocity s =ᶠ[𝓝 z] (-restrict momentum) ∘ fderiv ℝ (d.symbol s) := by
  have hn : ∀ᶠ y : Pair in 𝓝 z, y.snd ≠ 0 :=
    (WithLp.sndL 2 ℝ Space Space).continuous.continuousAt.eventually_ne hz
  filter_upwards [hn] with y hy
  change d.velocity s y = -column ((fderiv ℝ (d.symbol s) y).comp momentum)
  apply neg_eq_iff_eq_neg.mp
  apply ext_inner_right ℝ
  intro v
  rw [column_apply]
  exact (Momentum.first_partials hs hy 0 v).2

theorem force_eq (hs : s ∈ d.J) (hz : z.snd ≠ 0) :
    d.force s =ᶠ[𝓝 z] restrict spatial ∘ fderiv ℝ (fun y : Pair => d.symbol s y - ‖y.snd‖) := by
  have hn : ∀ᶠ y : Pair in 𝓝 z, y.snd ≠ 0 :=
    (WithLp.sndL 2 ℝ Space Space).continuous.continuousAt.eventually_ne hz
  filter_upwards [hn] with y hy
  have hh := (d.symbols_smooth hs hy).1.differentiableAt (by simp)
  have hc : ContDiffAt ℝ ∞ (fun z : Pair => ‖z.snd‖) y :=
    (WithLp.sndL 2 ℝ Space Space).contDiff.contDiffAt.norm ℝ hy
  change d.force s y = column
    ((fderiv ℝ (fun z : Pair => d.symbol s z - ‖z.snd‖) y).comp spatial)
  apply ext_inner_right ℝ
  intro v
  rw [column_apply, ContinuousLinearMap.comp_apply, fderiv_fun_sub hh (hc.differentiableAt (by simp)),
    _root_.sub_apply, flat_zero hy v, sub_zero]
  exact (Momentum.first_partials hs hy v 0).1

theorem derivatives (m : ℕ) (hs : s ∈ d.J) (hz : z.snd ≠ 0) :
    jet m (d.velocity s) z ≤ jet (m+1) (d.symbol s) z ∧
    jet m (d.force s) z ≤ jet (m+1) (fun u : Pair => d.symbol s u - ‖u.snd‖) z := by
  have hh := (d.symbols_smooth hs hz).1
  have hc : ContDiffAt ℝ ∞ (fun y : Pair => ‖y.snd‖) z :=
    (WithLp.sndL 2 ℝ Space Space).contDiff.contDiffAt.norm ℝ hz
  have hp (v : Space) : ‖momentum v‖ = ‖v‖ := WithLp.norm_toLp_snd 2 Space Space v
  have hx (v : Space) : ‖spatial v‖ = ‖v‖ := WithLp.norm_toLp_fst 2 Space Space v
  have hv (T : Pair →L[ℝ] ℝ) : ‖(-restrict momentum) T‖ ≤ ‖T‖ := by
    rw [_root_.neg_apply, norm_neg]
    exact restrict_le hp T
  rw [Optical.JetProducts.congr (velocity_eq hs hz), Optical.JetProducts.congr (force_eq hs hz)]
  exact ⟨(SymbolJets.post _ hv (hh.fderiv_right (by simp)) m).trans derivative,
    (SymbolJets.post _ (restrict_le hx) ((hh.sub hc).fderiv_right (by simp)) m).trans derivative⟩

theorem symbols {m : ℕ} {L ε : ℝ}
    (h : ∀ s ∈ d.J, ∀ z : Pair, z.fst ∈ ScaledPhase.D → z.snd ∈ ScaledPhase.M →
      jet (m+1) (fun u : Pair => d.symbol s u - ‖u.snd‖) z ≤ L * ε ∧
      jet (m+1) (d.symbol s) z ≤ L) :
    Momentum.Symbols d m L ε := by
  intro s hs z hy hp
  obtain ⟨h₁,h₂⟩ := h s hs z hy hp
  obtain ⟨hv,hw⟩ := derivatives m hs (ScaledPhase.M_ne hp)
  exact ⟨hv.trans h₂,hw.trans h₁⟩

end Curvature.Exterior.PhaseSymbols
