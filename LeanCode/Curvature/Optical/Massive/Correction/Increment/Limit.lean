import Curvature.Optical.Hodge.Analysis.Time

/-! # Identification of an L² derivative by a pointwise formula -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Sobolev (L2Class)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem limit {v : ℝ → L2Class 2 W} {F : ℝ → X → W} {d : L2Class 2 W}
    {t : ℝ} {g : X → W} (he : ∀ r, ⇑(v r) =ᵐ[volume] F r)
    (hd : HasDerivAt v d t) (hg : ∀ x, HasDerivAt (fun r => F r x) (g x) t) :
    ⇑d =ᵐ[volume] g := by
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  have hs := hd.tendsto_slope_zero.comp hr
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have ha (a : ℝ) :
      ⇑(a⁻¹ • (v (t+a) - v t)) =ᵐ[volume] fun x => a⁻¹ • (F (t+a) x - F t x) :=
    (Lp.coeFn_smul a⁻¹ _).trans (((Lp.coeFn_sub _ _).trans
      ((he (t+a)).sub (he t))).const_smul _)
  filter_upwards [hk',ae_all_iff.mpr fun n => ha (r (k n))] with x hx h
  have hlim := (hg x).tendsto_slope_zero.comp (hr.comp hk.tendsto_atTop)
  exact tendsto_nhds_unique hx (hlim.congr fun n => (h n).symm)

end Curvature.Optical.Massive.Correction.Increment
