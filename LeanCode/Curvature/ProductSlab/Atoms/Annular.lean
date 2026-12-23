import Curvature.ProductSlab.Atoms.Data

/-!
# The bands in the two conventions

Lemma `st:fd163-1:annular`. The identity and the real part are bounded real linear maps which
commute with the frame derivatives of smooth functions and do not increase lengths. Hence the
functions `F_p = R(S_σf_p)` are smooth through the caps and satisfy the band bounds of
Definition `st:fm163-1:bands` with the same masses `b_p = ‖λ²f_p‖₂`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Angular.Frequency (Sign)
open Wave (Point)
open Wave.Normal

namespace Product

variable {S : ℝ} (P : Product S)

/-- The function `F_p = R(S_σf_p)`. -/
def band (ψ : Partition) (R : Convention) (σ : Sign) (f : Space → ℂ) (p : ℤ) (q : Point 3) : ℂ :=
  R.map (P.wave σ (ψ.piece f p) q)

variable {v : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S)) (R : Convention)
include hv

theorem convention_smooth : ContDiffOn ℝ ∞ (fun q => R.map (v q)) (strip 0 S) :=
  R.map.contDiff.comp_contDiffOn hv

/-- The conventions commute with the first and second frame derivatives. -/
theorem convention_deriv {q : Point 3} (hq : q ∈ strip 0 S) (i j : Fin 3) :
    P.d i (fun q => R.map (v q)) q = R.map (P.d i v q) ∧
      P.d i (P.d j fun q => R.map (v q)) q = R.map (P.d i (P.d j v) q) :=
  ⟨P.d_clm hv hq i R.map,(P.d_congr (fun _ hy => P.d_clm hv hy j R.map) hq i).trans
    (P.d_clm (P.d_smooth hv j) hq i R.map)⟩

/-- The lengths of both derivative arrays decrease. -/
theorem convention_le {q : Point 3} (hq : q ∈ strip 0 S) :
    ‖P.grad (fun q => R.map (v q)) q‖ ≤ ‖P.grad v q‖ ∧
      ‖P.grad₂ (fun q => R.map (v q)) q‖ ≤ ‖P.grad₂ v q‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  refine ⟨Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_),
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)⟩
  · rw [grad_apply,grad_apply,(P.convention_deriv hv R hq i i).1]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.norm_map_le _) 2
  · rw [grad₂_apply,grad₂_apply,(P.convention_deriv hv R hq i.1 i.2).2]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.norm_map_le _) 2

/-- The norms in `L^q(dℳ)` and `L^q_tL^r` decrease. -/
theorem convention_norms (q r : ℝ≥0∞) :
    eLpNorm (P.grad fun p => R.map (v p)) q P.vol ≤ eLpNorm (P.grad v) q P.vol ∧
    eLpNorm (P.grad₂ fun p => R.map (v p)) q P.vol ≤ eLpNorm (P.grad₂ v) q P.vol ∧
    P.mixed q r (P.grad fun p => R.map (v p)) ≤ P.mixed q r (P.grad v) := by
  have hs : ∀ᵐ p ∂P.vol, p ∈ strip 0 S :=
    (P.volumeOn_ac _).ae_le (ae_restrict_mem (strip_measurable S))
  refine ⟨eLpNorm_mono_ae (hs.mono fun p hp => (P.convention_le hv R hp).1),
    eLpNorm_mono_ae (hs.mono fun p hp => (P.convention_le hv R hp).2),
    eLpNorm_mono_enorm_ae ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact eLpNorm_mono fun x => (P.convention_le (q := (t,x)) hv R ⟨ht,mem_univ x⟩).1

end Product

/-- **Lemma** `st:fd163-1:annular`. For amplitudes with `λ²f ∈ L²(dξ)`, either sign, each integer p
and the identity or the real part, `F_p = R(S_σf_p)` is smooth through the caps, and `dF_p`, `d²F_p`
have the band bounds with the mass `b_p = ‖λ²f_p‖₂`. -/
theorem annular_bands {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (D : AtomData P K X) (R : Convention)
    (σ : Sign) (p : ℤ) {f : Space → ℂ} (h : MemLp (weighted f) 2 volume) :
    ContDiffOn ℝ ∞ (P.band D.ψ R σ f p) (strip 0 S) ∧
    MemLp (P.grad (P.band D.ψ R σ f p)) 4 P.vol ∧ MemLp (P.grad₂ (P.band D.ψ R σ f p)) 4 P.vol ∧
    (0 ≤ p →
      eLpNorm (P.grad (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ (-(p:ℝ) / 2)) * D.ψ.mass f p ∧
      eLpNorm (P.grad₂ (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 2)) * D.ψ.mass f p) ∧
    (p < 0 →
      eLpNorm (P.grad (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ (-(p:ℝ) / 4)) * D.ψ.mass f p ∧
      eLpNorm (P.grad₂ (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 4)) * D.ψ.mass f p ∧
      P.mixed 2 7 (P.grad (P.band D.ψ R σ f p)) ≤
        ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 14)) * D.ψ.mass f p) := by
  have hv : ContDiffOn ℝ ∞ (P.wave σ (D.ψ.piece f p)) (strip 0 S) := Product.band_smooth h σ p
  have hb := D.estimates.bands
  have hs : ContDiffOn ℝ ∞ (P.band D.ψ R σ f p) (strip 0 S) := Product.convention_smooth hv R
  obtain ⟨n₁,n₂,-⟩ := P.convention_norms hv R 4 7
  obtain ⟨-,-,n₃⟩ := P.convention_norms hv R 2 7
  have hm := hb.memLp h σ p
  have b₁ := n₁.trans (hb.first h σ p)
  have b₂ := n₂.trans (hb.second h σ p)
  refine ⟨hs,⟨P.measurable_on (P.grad_smooth hs).continuousOn Subset.rfl,n₁.trans_lt hm.1.2⟩,
    ⟨P.measurable_on (P.grad₂_smooth hs).continuousOn Subset.rfl,n₂.trans_lt hm.2.2⟩,
    fun hp => ?_,fun hp => ?_⟩
  · rw [if_pos hp] at b₁ b₂
    exact ⟨b₁,b₂⟩
  · rw [if_neg (not_le.mpr hp)] at b₁ b₂
    exact ⟨b₁,b₂,n₃.trans (hb.mixed h σ p hp)⟩

end Curvature.ProductSlab.FixedPhase
