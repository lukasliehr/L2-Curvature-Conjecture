import Curvature.Atoms.Sheet.SameRange
import Curvature.Measure.Coarea.Temporal.Measures
import Curvature.ProductSlab.Volume
import Curvature.Strichartz.FixedFace.Labels

/-!
# Measures and norms in normal labels

For `st:a20-fixed-bands:estimates`. In normal labels the leaf volume of the slab is the volume
`dμ_t` of the product and `d𝓜` is `n dt dμ_t`. Hence the norms on the leaves and on the slab are the
norms on the product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space Sphere)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open ProductSlab (Framed)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold Atoms.FramedSlab.countable

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Space)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b₄" => EuclideanSpace.basisFun (Fin 4) ℝ

private theorem volume_of_eq {Q : Type*} [TopologicalSpace Q] [ChartedSpace Space Q]
    [IsManifold S₃ ∞ Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    {g k : BilinearField S₃ Q} (hg : IsRiemannian S₃ g) (hk : IsRiemannian S₃ k) (he : g = k) :
    hg.toSmoothMetric.volumeMeasure b₃ = hk.toSmoothMetric.volumeMeasure b₃ := by
  subst he
  rfl

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {S : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]

/-- A time of the slab as a time of the product. -/
def labelTime (h : Atoms.FramedSlab g J t 0 S o) (D : Framed S) (s : J) : D.full.J :=
  ⟨s.val,(h.slab.interval ▸ s.property : s.val ∈ Icc 0 S)⟩

namespace NormalLabels

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {h : Atoms.FramedSlab g J t 0 S o} {D : Framed S} {Ψ : M ≃ₜ D.full.J × Space}
  (L : NormalLabels h D Ψ)
include L

/-- The labels map each leaf isometrically to the slice of the product at the same time. -/
theorem leaf_isometry (s : J) : ∃ e : Leaf J t s ≃ₜ Space,
    (∀ x : Leaf J t s, (labelTime h D s,e x) = Ψ x.val) ∧
      MeasurePreserving e (h.slab.volume s) (D.μ (D.time D.full (labelTime h D s))) := by
  let r := labelTime h D s
  let i : Leaf J t s → D.full.J × Space := Ψ ∘ inclusion J t s
  have hs := h.slab.slab.smooth s
  have hi : ContMDiff S₃ A ∞ i := L.etale.smooth.comp hs
  have ei : Topology.IsEmbedding i := Ψ.isEmbedding.comp (h.slab.slab.embedding s)
  have hd (q : Leaf J t s) := mfderiv_comp q (L.etale.mdiff (inclusion J t s q))
    (hs.mdifferentiable (by simp) q)
  have di (q : Leaf J t s) : Function.Injective (mfderiv S₃ A i q) := by
    rw [hd]
    exact (L.etale.invertible _).injective.comp (h.slab.slab.immersion s q)
  have hG : inducedField S₃ A₄ (inclusion J t s) g = inducedField S₃ A i (D.metric D.full) := by
    rw [L.metric]
    funext q
    ext v w
    exact congrArg₂ (fun x y => D.metric D.full (i q) x y) (DFunLike.congr_fun (hd q) v).symm
      (DFunLike.congr_fun (hd q) w).symm
  have hg : IsRiemannian S₃ (inducedField S₃ A i (D.metric D.full)) :=
    hG ▸ h.slab.slab.slice_metric s
  have hr : range i = range (slice r : Space → D.full.J × Space) := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(Ψ x.val).2,Prod.ext (Subtype.ext ((x.property).symm.trans (L.clock x.val).symm)) rfl⟩
    · rintro ⟨x,rfl⟩
      have ht : t (Ψ.symm (r,x)) = s.val := by
        rw [← L.clock,Ψ.apply_symm_apply]
        rfl
      exact ⟨⟨Ψ.symm (r,x),ht⟩,Ψ.apply_symm_apply _⟩
  obtain ⟨e,h₁,hm⟩ := Atoms.exists_isometry b₃ hi (slice_smooth r) ei (slice_embedding r) di
    (ProductSlab.slice_injective r) hr hg ((D.slab D.full).slice_metric r)
  refine ⟨e.toHomeomorph,fun x => congrFun h₁ x,?_⟩
  have h₂ : h.slab.volume s = hg.toSmoothMetric.volumeMeasure b₃ :=
    volume_of_eq (h.slab.slab.slice_metric s) hg hG
  have h₃ : ((D.slab D.full).slice_metric r).toSmoothMetric.volumeMeasure b₃ =
      D.μ (D.time D.full r) := volume_of_eq ((D.slab D.full).slice_metric r)
        (D.riemannian (D.time D.full r)) (D.slice_metric D.full r)
  rw [h₂,← h₃]
  exact hm

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem lapse_eq (p : M) : lapse A₄ g t p = D.n D.full (Ψ p) := by
  have e₁ := L.metric
  have e₂ := L.clock_eq
  subst e₁ e₂
  exact L.etale.lapse (D.setting D.full).metric.toSmoothMetric (D.setting D.full).clock p

/-- The labels carry the volume of the slab to `n dt dμ_t`. -/
theorem space_measure : h.slab.spaceVolume.map Ψ = D.vol D.full := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm : Measurable Ψ := Ψ.continuous.measurable
  have hn := (D.n_continuous D.full).measurable.ennreal_ofReal
  have hJ : J.carrier = Icc D.full.a D.full.b := h.slab.interval
  let R (r : ℝ) := ∫⁻ p, F (Ψ p) * ENNReal.ofReal (lapse A₄ g t p) ∂h.slab.slab.slice b₃ r
  have hc : (∫⁻ p, F (Ψ p) ∂h.slab.spaceVolume) = ∫⁻ r in J.carrier, R r :=
    h.slab.slab.coarea b₄ b₃ (hF.comp hm)
  rw [lintegral_map hF hm,hc,D.lintegral_vol D.full hF,hJ,← D.full.lintegral_dt]
  refine lintegral_congr fun r => ?_
  let s : J := ⟨r.val,hJ ▸ r.property⟩
  obtain ⟨e,h₁,h₂⟩ := L.leaf_isometry s
  have hf : Measurable fun p => F (Ψ p) * ENNReal.ofReal (lapse A₄ g t p) := by
    simp only [L.lapse_eq]
    exact (hF.comp hm).mul (hn.comp hm)
  have hx : Measurable fun x : Space => F (r,x) * ENNReal.ofReal (D.n D.full (r,x)) :=
    (hF.mul hn).comp (slice_embedding r).continuous.measurable
  refine (h.slab.slab.lintegral_slice b₃ s hf).trans (Eq.trans ?_ (h₂.lintegral_comp hx))
  refine lintegral_congr fun x => ?_
  have hy : (r,e x) = Ψ x.val := h₁ x
  rw [hy,← L.lapse_eq]
  rfl

variable {F : Type*} [NormedAddCommGroup F]

theorem leaf_norm (p : ℝ≥0∞) (s : J) (G : D.full.J × Space → F) :
    leafNorm h p s (G ∘ Ψ) = D.norm D.full p G (labelTime h D s) := by
  obtain ⟨e,h₁,h₂⟩ := L.leaf_isometry s
  rw [Framed.norm,← h₂.map_eq,e.measurableEmbedding.eLpNorm_map_measure]
  exact congrArg (fun f => eLpNorm f p _) (funext fun x => congrArg G (h₁ x).symm)

theorem space_norm (p : ℝ≥0∞) (G : D.full.J × Space → F) :
    spaceNorm h p (G ∘ Ψ) = D.total D.full p G := by
  rw [Framed.total,← L.space_measure,Ψ.measurableEmbedding.eLpNorm_map_measure]
  rfl

theorem space_class (p : ℝ≥0∞) (G : D.full.J × Space → F) :
    MemLp (G ∘ Ψ) p h.slab.spaceVolume ↔ MemLp G p (D.vol D.full) := by
  rw [← L.space_measure,Ψ.measurableEmbedding.memLp_map_measure_iff]

end NormalLabels
end Curvature.Strichartz.FixedFace
