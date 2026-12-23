import Curvature.Strategy.NormalGraph.CollarArrays
import Curvature.Strategy.PrefixWaves.Multiplier
import Curvature.Strategy.PrefixWaves.Norms
import Curvature.Strategy.Provisional.JointPhase
import Curvature.Strategy.Provisional.WaveFlux
import Curvature.Strichartz.FixedFace.Data

/-!
# Construction of the fixed-face wave data

Lemma `st:fd152-2:wave-data`. Prefix inputs with the normal, angular and lapse records, with the
scalar premise at `β = M²ε` and with `max(η,β) ≤ η_*/K_W`, `η_* = (40K_W·10⁴K_W²)⁻¹`, give the
fixed-face data for the labelled product and its signed phases. The constant is `K = K_W` of
`st:fd152-2:wave-norms`, the coefficient bound is `K_W m`, the scalar constant is β and the weight
is `η_*`. The constant `K_W` depends on the distortion parameter and the lapse constant only.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (cartesian cartesian_gradient_norm metricArray metricArray_eq prefixConstant)
open Optical.NormalizedPhase.Interval
open ProductSlab (η₀)
open Provisional
open Restart.Completed (metricSlope arr₃)
open Strichartz.FixedFace (WaveData)
open _root_.Curvature.Sobolev (classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Slope

variable {S d : ℝ} (G : Geometry S d) {t : ℝ}

/-- The leaves of the labelled product carry the metrics `g(t)`. -/
theorem labelled_leaf (ht : t ∈ Icc 0 S) : G.labelled.leaf t = fun x => G.g (t,x) := by
  rw [G.labelled.leaf_apply G.labelled.full ht]
  funext x
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    labelled_form G ⟨t,ht⟩ x v w

/-- The two arrangements of the first derivatives of the metric have the same norm. -/
theorem slope_leaf (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => arr₃ (fderiv ℝ (G.labelled.leaf t) x)) 3 volume =
      eLpNorm (classicalGradient (metricArray G.toFramed t)) 3 volume := by
  have hs : ContDiff ℝ ∞ (G.labelled.leaf t) :=
    Restart.Completed.slice_smooth (G.labelled.leaf_smooth G.labelled.full) ht
  have he : metricArray G.toFramed t = fun x => cartesian (G.labelled.leaf t x) :=
    (metricArray_eq G.toFramed t).trans
      (funext fun x => congrArg cartesian (congrFun (labelled_leaf G ht) x).symm)
  rw [he]
  exact eLpNorm_congr_norm_ae (.of_forall fun x =>
    (cartesian_gradient_norm (hs.differentiable (by simp) x)).1.symm)

theorem slope_le : metricSlope G.labelled.leaf 0 S ≤
    ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray G.toFramed t)) 3 volume :=
  essSup_le_of_ae_le _ ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht =>
    (slope_leaf G ht).trans_le (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      eLpNorm (classicalGradient (metricArray G.toFramed t)) 3 volume) t ht)))

end Slope

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d d₀ K : ℝ}
    {z : Sizes}

/-- The two smallness conditions of the data for `max(η,β) ≤ η_*/K`. -/
theorem weight_threshold (hK : 1 ≤ K) (h : max z.η z.β ≤ η₀ K / K) :
    max (z.M ^ 2 * z.ε) (K * (z.M * z.ε)) ≤ η₀ K := by
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  have hw : 0 ≤ η₀ K := by
    unfold η₀ ProductSlab.C₁
    positivity
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  refine max_le (h₂.trans (div_le_self hw hK)) ?_
  calc K * (z.M * z.ε) ≤ K * (η₀ K / K) := mul_le_mul_of_nonneg_left (z.small.trans h₁) h₀.le
    _ = η₀ K := mul_div_cancel₀ _ h₀.ne'

/-- **Lemma** `st:fd152-2:wave-data`, for any constant K with the bounds of
`st:fd152-2:wave-norms`. -/
theorem wave_data (I : Inputs P D hs S d z) (N : NormalRecord I d₀)
    (hW : WaveNorms I.labelled K z.m) (hS : I.Scalar) (h : max z.η z.β ≤ η₀ K / K) :
    WaveData I.labelled (prefixConstant d₀) K z.ε z.M (η₀ K) where
  cut := prefix_cut I N.comparison hW.one_le
  slope := (slope_le I.toGeometry).trans_lt N.gradient_bounded
  joint σ := I.phases.joint_smooth σ
  balance := I.strip_balance N.comparison I.labelled.full
  tensors := hW.tensors
  sections := hW.sections
  eps_nonneg := z.range.1.le
  one_le_M := z.one_le
  weight_pos := by
    have h₀ : 0 < K := zero_lt_one.trans_le hW.one_le
    unfold η₀ ProductSlab.C₁
    positivity
  weight_le := le_rfl
  threshold := weight_threshold hW.one_le h
  coefficients := hW.coefficients
  multiplier α γ f hf := multiplier_bound I N.comparison hS
    (z.m_mem.1.trans_le z.m_le_β) α γ hf

/-- **Lemma** `st:fd152-2:wave-data`. The witness `K_W ≥ 1` of `st:fd152-2:wave-norms` is chosen
from the distortion parameter and the lapse constant. For every prefix with the normal, angular
and lapse records it gives the bounds of that lemma, and under the scalar premise and
`max(η,β) ≤ η_*/K_W` the fixed-face data with the weight `η_* = (40K_W·10⁴K_W²)⁻¹`. -/
theorem exists_wave_data (P : Choices p) (d₀ : ℝ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d K₀ : ℝ} {z : Sizes}
      (I : Inputs P D hs S d z), NormalRecord I d₀ → AngularRecord I K₀ → I.LapseBounded C →
        WaveNorms I.labelled K z.m ∧ (I.Scalar →
          max z.η z.β ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹ / K →
            WaveData I.labelled (prefixConstant d₀) K z.ε z.M (40 * K * (10 ^ 4 * K ^ 2))⁻¹) := by
  obtain ⟨K,hK,h⟩ := exists_wave_norms P d₀ hC
  exact ⟨K,hK,fun I N R hL => ⟨h I N.comparison R hL,
    fun hS hz => wave_data I N (h I N.comparison R hL) hS hz⟩⟩

end Curvature.Strategy.PrefixWaves
