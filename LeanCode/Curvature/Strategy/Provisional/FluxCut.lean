import Curvature.Strategy.Provisional.Phases

/-!
# The curvature flux on shorter prefixes

For the last assertion of `st:fm152-1:provisional-data`. The pair of phases restricts to `[0,r]`.
The inclusion of the shorter product is an isometric embedding, which maps the measure of a level
to the restricted measure of the level on `[0,S]`. A face over `[ρ,r]` lies in the face over
`[ρ,S]` with the same level, so that its flux is no larger.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S r : ℝ} {B : Framed S}

theorem rate_cut (hr : r ∈ Ioc 0 S) {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {z : ChartPoint} (hz : z ∈ slab r) :
    (cut B hr).product.rate z f = B.product.rate z f := by
  have hz' := slab_subset hr.2 hz
  have hd := hf.differentiableOn (by simp)
  refine (time_rate (cut B hr) hz ((hd z hz').mono (slab_subset hr.2))).symm.trans ?_
  exact (congrArg (fun D => D (B.T z)) (within_cut B hr hf hz)).trans (time_rate B hz' (hd z hz'))

/-- The inclusion of the prefix `[0,r] × ℝ³`. -/
def inset (B : Framed S) (hr : r ∈ Ioc 0 S) :
    (cut B hr).times × Space → B.times × Space :=
  ReferenceCut.cut (Icc_subset_Icc_right hr.2)

theorem cut_field (hr : r ∈ Ioc 0 S) :
    (cut B hr).field = inducedField A A (inset B hr) B.field := by
  funext q
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change B.metric (incl q) (dι q u) (dι q v) =
    B.metric (incl q) (dι _ (mfderiv A A (inset B hr) q u))
      (dι _ (mfderiv A A (inset B hr) q v))
  rw [inset,ReferenceCut.cut_deriv,ReferenceCut.cut_deriv]

namespace PhasePair

/-- The pair of phases on the prefix `[0,r]`. -/
def cut (Q : PhasePair B) (hr : r ∈ Ioc 0 S) : PhasePair (cut B hr) where
  u := Q.u
  smooth σ := NormalData.param_mono (Q.smooth σ) (Icc_subset_Icc_right hr.2)
  equation σ p hp θ :=
    (rate_cut hr (Q.phase_smooth σ θ) ⟨hp,mem_univ _⟩).trans
      (Q.equation σ p ⟨hp.1,hp.2.trans hr.2⟩ θ)
  regular σ p hp θ := Q.regular σ p ⟨hp.1,hp.2.trans hr.2⟩ θ

variable (Q : PhasePair B) (hr : r ∈ Ioc 0 S) (σ : Sign) (θ : Sphere)

theorem cut_RL {z : ChartPoint} (hz : z ∈ slab r) (a : Fin 4 × Fin 4 × Fin 4) :
    (Q.cut hr).RL σ θ z a = Q.RL σ θ z a := cut_four B hr hz _ _ _ _

/-- The measure of a level restricts to the prefix. -/
theorem cut_face (c : ℝ) : ((Q.cut hr).face σ θ c).map (inset B hr) =
    (Q.face σ θ c).restrict {q | q.1.val ∈ Icc 0 r} := by
  have hK : (Provisional.cut B hr).times.carrier ⊆ B.times.carrier := Icc_subset_Icc_right hr.2
  have H : ∀ (G : BilinearField A ((Provisional.cut B hr).times × Space))
      (n' : Coarea.NullSetting (V := Space) A G (Provisional.cut B hr).times
        (cutClock (Provisional.cut B hr).times) (fun _ => Space) slice
        (Coarea.oriented σ.val (Q.phase σ θ ∘ incl))),
      G = inducedField A A (inset B hr) B.field →
      ((n'.nuL (-σ.val * c)).map Subtype.val).map (inset B hr) =
        (Q.face σ θ c).restrict {q | q.1.val ∈ Icc 0 r} := by
    rintro _ n' rfl
    exact (ProductSlab.cut_etale hK).level_measure (Q.signed σ θ).null n'
      (ProductSlab.cut_embedding hK) hK (fun _ => ProductSlab.cut_mem_range hK) _
  exact H _ ((Q.cut hr).signed σ θ).null (cut_field hr)

/-- The flux over `[ρ,r]` is at most the flux over `[ρ,S]` for the same level. -/
theorem cut_flux (c ρ : ℝ) : (Q.cut hr).flux σ θ c ρ ≤ Q.flux σ θ c ρ := by
  have hK : (Provisional.cut B hr).times.carrier ⊆ B.times.carrier := Icc_subset_Icc_right hr.2
  have he : MeasurableEmbedding (inset B hr) := ProductSlab.cut_measurableEmbedding hK
  let f := fun q : B.times × Space => arrayNorm (Q.RL σ θ (incl q))
  have hf : (fun q => arrayNorm ((Q.cut hr).RL σ θ (incl q))) = f ∘ inset B hr :=
    funext fun q => congrArg arrayNorm (funext fun a => Q.cut_RL hr σ θ (incl_mem_slab q) a)
  rw [flux,hf,← he.eLpNorm_map_measure]
  refine eLpNorm_mono_measure _ ?_
  have hs : {q : (Provisional.cut B hr).times × Space | q.1.val ∈ Icc ρ r} =
      inset B hr ⁻¹' {q | q.1.val ∈ Icc ρ r} := rfl
  rw [hs,← he.restrict_map,cut_face,Measure.restrict_restrict (time_set _ _)]
  have ht : {q : B.times × Space | q.1.val ∈ Icc ρ r} ∩ {q | q.1.val ∈ Icc 0 r} ⊆
      {q | q.1.val ∈ Icc ρ S} := fun q hq => ⟨hq.1.1,hq.1.2.trans hr.2⟩
  exact Measure.restrict_mono ht le_rfl

end PhasePair
end Curvature.Strategy.Provisional
