import Curvature.Strategy.PrefixWaves.Norms
import Curvature.Strategy.WaveSource.Box
import Curvature.Strategy.WaveSource.Phase
import Curvature.Strichartz.FixedFace.Arrays
import Curvature.Strichartz.FixedFace.Data

/-!
# Smooth annular waves and their source

Lemma `st:fd152-4:source`. On the full product of prefix inputs the annular wave
`Φ = S_σf = ∫e^{iλu_σ}f dξ` is smooth through both caps. Two derivatives pass under the integral,
the signed equation removes the term of second order in the frequency, and `□u_σ = σb⁻¹τ` gives
`F = □Φ = iσ∫e^{iλu_σ}b⁻¹τλf dξ`. A common majorant `G ∈ L²(dx)` of `b⁻¹|τ|` therefore bounds
`|F(t,x)|` by `‖λf‖₁G(x)`, and `n√det g ≤ Λ^{3/2}` gives `F ∈ L²(dV)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.WaveSource

open Aggregation.AssembledError (boxAmplitude box_halfWave halfWave halfWave_param halfWave_regular
  phaseOperator)
open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Initial.Differentiate (unit)
open Optical
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.SlabCalculus (box box_linear)
open PrefixWaves (prefix_cut)
open Provisional
open Restart.Completed.Annular (LocallyExtends waveIntegral_eq)
open Strichartz (Annular boxD moment_zero radialPower radialPower_moment wave)
open Strichartz.FixedFace (SmoothParts jointPhase smoothParts_iff)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Product

variable {S d : ℝ} (G : Geometry S d) (σ : Sign) (f : Space → ℂ)

/-- The annular wave of the labelled data is the one of the normal product. -/
theorem wave_labels (q : G.labelled.full.J × Space) :
    wave (jointPhase G.labelled σ) f q = halfWave (G.transported.u σ) f (incl q) :=
  (congrFun (waveIntegral_eq _ f) q).symm

variable {f} (hf : Annular f)
include hf

/-- The annular wave is smooth in the normal labels, up to the caps. -/
theorem wave_contDiff : ContDiffOn ℝ ∞ (halfWave (G.transported.u σ) f)
    (Slab.side G.times.carrier Space) := by
  refine contDiffOn_infty.mpr fun m => ?_
  exact (halfWave_regular (J := G.times) (E := Space) (G.transported.smooth σ) hf m
    (chartAt Space 0) (chart_mem_maximalAtlas _)).mono fun _ hz => ⟨hz.1,mem_univ _⟩

/-- `□Φ` of the labelled data in terms of the normal product. -/
theorem box_wave (q : G.labelled.full.J × Space) :
    boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f) q =
      box G.transported.slab (halfWave (G.transported.u σ) f) (incl q) := by
  have hw := wave_contDiff G σ hf
  have hr := halfWave_regular (J := G.times) (E := Space) (G.transported.smooth σ) hf 2
  have key (L : ℂ →L[ℝ] ℝ) : (G.labelled.setting G.labelled.full).box
      (fun q => L (wave (jointPhase G.labelled σ) f q)) q =
        L (box G.transported.slab (halfWave (G.transported.u σ) f) (incl q)) := by
    have h := box_labels G (W := G.labelled.full) (L.contDiff.comp_contDiffOn hw) Subset.rfl q
    rw [show (fun q => L (wave (jointPhase G.labelled σ) f q)) =
      (L ∘ halfWave (G.transported.u σ) f) ∘ incl from
        funext fun q => congrArg L (wave_labels G σ f q)]
    exact h.trans (box_linear G.transported.slab hr L q.1.property)
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- `F = i∫e^{iλu_σ}(□u_σ)λf dξ` with `□u_σ = σb⁻¹τ`, on the closed slab. -/
theorem source_formula (q : G.labelled.full.J × Space) :
    boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f) q =
      Complex.I * ∫ ξ : Space, if ξ = 0 then 0 else
        (Complex.exp (Complex.I * ↑(‖ξ‖ * G.transported.u σ (q.1.val,q.2,unit ξ))) *
          radialPower 1 f ξ) • ((σ.val * ((G.transported.b σ (incl q) (unit ξ))⁻¹ *
            PhaseSlab.tau (G.transported.phase σ) (incl q) (unit ξ)) : ℝ) : ℂ) := by
  have hq : (incl q).1 ∈ (Time.Domain.closedInterval G.transported.pos).carrier := q.1.property
  rw [box_wave G σ hf,box_halfWave G.transported.slab (G.transported.smooth σ)
    (eikonal G.transported σ) (hf.moment 2) hq]
  refine congrArg (Complex.I * ·) (integral_congr_ae (.of_forall fun ξ => ?_))
  by_cases hξ : ξ = 0
  · exact (if_pos hξ).trans (if_pos hξ).symm
  · refine ((if_neg hξ).trans ?_).trans (if_neg hξ).symm
    exact congrArg _ (congrArg Complex.ofReal
      (boxAmplitude_eq G.transported σ (p := incl q) hq (unit ξ)))

/-- `λf` is absolutely integrable. -/
theorem first_moment : Integrable (fun ξ : Space => ‖ξ‖ * ‖f ξ‖) volume := by
  have h : Integrable (radialPower 1 f) volume :=
    moment_zero (radialPower_moment (m := 0) (k := 1) (by simpa using hf.moment 1))
  refine h.norm.congr (.of_forall fun ξ => ?_)
  change ‖(‖ξ‖:ℂ) ^ 1 * f ξ‖ = ‖ξ‖ * ‖f ξ‖
  rw [pow_one,norm_mul,Complex.norm_real,norm_norm]

/-- `|F(t,x)| ≤ ‖λf‖₁ C` where C bounds `b⁻¹|τ|` at the point for all angles. -/
theorem source_bound (q : G.labelled.full.J × Space) {C : ℝ}
    (hC : ∀ θ, (G.transported.b σ (incl q) θ)⁻¹ *
      |PhaseSlab.tau (G.transported.phase σ) (incl q) θ| ≤ C) :
    ‖boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f) q‖ ≤
      (∫ ξ : Space, ‖ξ‖ * ‖f ξ‖) * C := by
  have hq : (incl q).1 ∈ Icc 0 S := q.1.property
  rw [source_formula G σ hf,norm_mul,Complex.norm_I,one_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((first_moment hf).mul_const C) (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · rw [if_pos hξ,norm_zero,hξ,norm_zero,zero_mul,zero_mul]
  · have h₁ : ‖Complex.exp (Complex.I * ↑(‖ξ‖ * G.transported.u σ (q.1.val,q.2,unit ξ)))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    have h₂ : ‖radialPower 1 f ξ‖ = ‖ξ‖ * ‖f ξ‖ := by
      change ‖(‖ξ‖:ℂ) ^ 1 * f ξ‖ = _
      rw [pow_one,norm_mul,Complex.norm_real,norm_norm]
    have h₃ : |σ.val| = 1 := TransportedDatum.sign_abs σ
    rw [if_neg hξ,norm_smul,norm_mul,h₁,one_mul,h₂,Complex.norm_real,Real.norm_eq_abs,abs_mul,h₃,
      one_mul,abs_mul,abs_of_pos (inv_pos.mpr (G.transported.b_pos hq))]
    exact mul_le_mul_of_nonneg_left (hC (unit ξ)) (by positivity)

/-- The annular wave and its source are smooth through the caps. -/
theorem wave_smooth : LocallyExtends A ∞ (wave (jointPhase G.labelled σ) f) ∧
    LocallyExtends A ∞
      (boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f)) := by
  have hw := wave_contDiff G σ hf
  have key (L : ℂ →L[ℝ] ℝ) : SmoothScalar A
      fun q => L (wave (jointPhase G.labelled σ) f q) := by
    rw [show (fun q => L (wave (jointPhase G.labelled σ) f q)) =
      (L ∘ halfWave (G.transported.u σ) f) ∘ incl from
        funext fun q => congrArg L (wave_labels G σ f q)]
    exact ProductSlab.strip_scalar (W := G.labelled.full) (L.contDiff.comp_contDiffOn hw)
  have h : SmoothParts A (wave (jointPhase G.labelled σ) f) :=
    ⟨key Complex.reCLM,key Complex.imCLM⟩
  exact ⟨smoothParts_iff.mp h,smoothParts_iff.mp (h.box _)⟩

end Product

section Prefix

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) (σ : Sign) {f : Space → ℂ}
    (hf : Annular f) {G : Space → ℝ} (hG : MemLp G 2 volume)
    (hb : ∀ p ∈ slab S, ∀ θ, (I.transported.b σ p θ)⁻¹ *
      |PhaseSlab.tau (I.transported.phase σ) p θ| ≤ G p.2)
include hc hf hG hb

/-- **Lemma** `st:fd152-4:source`. For f in `L²(dξ)` which vanishes almost everywhere off a compact
annulus of positive inner radius, and a common majorant `G ∈ L²(dx)` of `b⁻¹|τ|` for the phase
`u_σ`, the wave `Φ = S_σf` and its source `F = □Φ` are smooth through the caps, F lies in `L²(dV)`
and `|F(t,x)| ≤ ‖λf‖_{L¹(dξ)}G(x)`. -/
theorem _root_.Curvature.Strategy.Provisional.Inputs.wave_source :
    let Φ := wave (jointPhase I.labelled σ) f
    let F := boxD (I.labelled.setting I.labelled.full) Φ
    LocallyExtends A ∞ Φ ∧ LocallyExtends A ∞ F ∧ MemLp F 2 (I.labelled.vol I.labelled.full) ∧
      Integrable (fun ξ : Space => ‖ξ‖ * ‖f ξ‖) volume ∧
        ∀ q, ‖F q‖ ≤ (∫ ξ : Space, ‖ξ‖ * ‖f ξ‖) * G q.2 := by
  intro Φ F
  have hs := wave_smooth I.toGeometry σ hf
  have hF (q : I.labelled.full.J × Space) : ‖F q‖ ≤ (∫ ξ : Space, ‖ξ‖ * ‖f ξ‖) * G q.2 :=
    source_bound I.toGeometry σ hf q fun θ => hb (incl q) ⟨q.1.property,mem_univ _⟩ θ
  refine ⟨hs.1,hs.2,?_,first_moment hf,hF⟩
  have hm : Continuous F := continuous_iff_continuousAt.mpr fun q =>
    ((smoothParts_iff.mpr hs.2).mdifferentiable q).continuousAt
  refine (prefix_cut I hc le_rfl).memLp_vol.mpr
    ((hG.comp_snd I.labelled.full.dt).of_le_mul (c := ∫ ξ : Space, ‖ξ‖ * ‖f ξ‖)
      hm.aestronglyMeasurable (.of_forall fun q => (hF q).trans ?_))
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (integral_nonneg fun ξ => by positivity)

end Prefix

end Curvature.Strategy.WaveSource
