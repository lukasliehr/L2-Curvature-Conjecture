import Curvature.Strategy.Selected.PrefixFaces

/-!
# The curvature flux of a prefix in the labels of the full slab

For `st:fd152-4:prefix-inputs`. The curvature and the generator `L = T + N` of a signed phase are
natural under the normal product. So the norm of `R(·,·,·,L)` on a level over a window `[ρ,r]` of
the restricted slab is the flux of the cut label product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Space Sphere)
open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Optical
open Optical.Lapse.Labels
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Provisional (slab_subset)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4
local notation "E₃" => Harmonic.X
local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "A" => Optical.NormalizedPhase.Interval.model

universe u

namespace Slab

variable (S : Slab.{u}) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ} (hr : r ∈ Ioc 0 S.τ)

/-- The curvature of the label product is the curvature of the prefix on the pushed vectors. -/
theorem prefixMap_four {z : ChartPoint} (hz : z ∈ Lapse.slab r) (X Y Z W : ChartPoint) :
    (S.framed Ψ).four z X Y Z W =
      (S.initial hr).metric.toSmoothMetric.four (S.prefixMap Ψ hr z)
        (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z X)
        (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z Y)
        (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z Z)
        (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z W) := by
  have hz' : z ∈ Lapse.slab S.τ := slab_subset hr.2 hz
  refine (four_push (S.coords_product Ψ) hz' X Y Z W).trans ?_
  have h := (S.initial hr).metric.toSmoothMetric.jet_map S.metric.toSmoothMetric
    ((S.inc_smooth hr.1 hr.2).mdifferentiable (by simp)) (S.inc_extensions hr.1 hr.2) rfl
    (S.inc_metric hr.1 hr.2) 0 (S.prefixMap Ψ hr z)
    ![push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z X,
      push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z Y,
      push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z Z,
      push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z W]
  refine Eq.trans ?_ h.symm
  have hg (p q : S.M) (hp : p = q) (a b c d a' b' c' d' : E₄) (ha : a = a') (hb : b = b')
      (hc : c = c') (hd : d = d') : S.metric.toSmoothMetric.four p a b c d =
        S.metric.toSmoothMetric.four q a' b' c' d' := by
    subst hp ha hb hc hd
    rfl
  exact hg _ _ (S.prefixMap_inc Ψ hr hz).symm _ _ _ _ _ _ _ _ (S.prefixMap_push Ψ hr hz X).symm
    (S.prefixMap_push Ψ hr hz Y).symm (S.prefixMap_push Ψ hr hz Z).symm
    (S.prefixMap_push Ψ hr hz W).symm

end Slab

namespace Phases

variable {S : Slab.{u}} (P : Phases S) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ}
    (hr : r ∈ Ioc 0 S.τ) (σ : Optical.NormalData.Sign) (θ : Sphere)

/-- The generator of the phase in the labels is mapped to the generator of the restricted phase. -/
theorem prefix_L (q : (Provisional.cut (S.framed Ψ) hr).times × E₃) :
    (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) (incl q)
      (((P.inLabels Ψ).cut hr).L σ θ (incl q)) : E₄) =
        ((P.restrict hr.1 hr.2).signed σ θ).null.L (S.prefixMap Ψ hr (incl q)) := by
  let S' := S.initial hr
  let Φ : (Provisional.cut (S.framed Ψ) hr).times × E₃ → S'.M := S.prefixMap Ψ hr ∘ incl
  have ht : cutClock (Provisional.cut (S.framed Ψ) hr).times = S'.t ∘ Φ := funext fun q => by
    have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
    exact (S.prefixMap_time Ψ hr hz).symm
  have hw : Coarea.oriented σ.val (((P.inLabels Ψ).cut hr).phase σ θ ∘
      (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → ChartPoint)) =
      Coarea.oriented σ.val (fun p => (P.restrict hr.1 hr.2).u σ (p,θ)) ∘ Φ := funext fun q => by
    have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
    exact congrArg (-σ.val * ·) (P.prefix_phase Ψ hr σ θ hz).symm
  have H : ∀ (G : BilinearField A ((Provisional.cut (S.framed Ψ) hr).times × Space))
      (τ w : (Provisional.cut (S.framed Ψ) hr).times × Space → ℝ)
      (n' : Coarea.NullSetting (V := Space) A G (Provisional.cut (S.framed Ψ) hr).times
        τ (fun _ => Space) slice w),
      G = inducedField A A₄ Φ S'.g → τ = S'.t ∘ Φ →
      w = Coarea.oriented σ.val (fun p => (P.restrict hr.1 hr.2).u σ (p,θ)) ∘ Φ →
      (mfderiv A A₄ Φ q (n'.L q) : E₄) =
        ((P.restrict hr.1 hr.2).signed σ θ).null.L (Φ q) := by
    rintro _ _ _ n' rfl rfl rfl
    exact (S.prefixMap_etale Ψ hr).null_L ((P.restrict hr.1 hr.2).signed σ θ).null n' q
  refine Eq.trans ?_ (H _ _ _ (((P.inLabels Ψ).cut hr).signed σ θ).null (S.prefixMap_field Ψ hr)
    ht hw)
  refine Eq.trans ?_ (map_deriv (S.prefixMap_product Ψ hr) q _).symm
  exact congrArg (fun v => (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) (incl q)
    v : E₄)) (((P.inLabels Ψ).cut hr).signed_L σ θ q).symm

/-- The curvature contracted with the generator in the two descriptions. -/
theorem prefix_RL (q : (Provisional.cut (S.framed Ψ) hr).times × E₃)
    (a : Fin 4 × Fin 4 × Fin 4) : ((P.inLabels Ψ).cut hr).RL σ θ (incl q) a =
      (S.initial hr).RL (S.prefixMap Ψ hr (incl q))
        (((P.restrict hr.1 hr.2).signed σ θ).null.L (S.prefixMap Ψ hr (incl q))) a := by
  have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
  refine (Provisional.cut_four (S.framed Ψ) hr hz _ _ _ _).trans ?_
  refine (S.prefixMap_four Ψ hr hz _ _ _ _).trans ?_
  have hg (p : (S.initial hr).M) (a b c d a' b' c' d' : E₄) (ha : a = a') (hb : b = b')
      (hc : c = c') (hd : d = d') : (S.initial hr).metric.toSmoothMetric.four p a b c d =
        (S.initial hr).metric.toSmoothMetric.four p a' b' c' d' := by
    subst ha hb hc hd
    rfl
  exact hg _ _ _ _ _ _ _ _ _ (S.prefixMap_frame Ψ hr hz a.1) (S.prefixMap_frame Ψ hr hz a.2.1)
    (S.prefixMap_frame Ψ hr hz a.2.2) (P.prefix_L Ψ hr σ θ q)

/-- The flux of the cut label product is the one of the restricted slab. -/
theorem prefix_curvature (c ρ : ℝ) : ((P.inLabels Ψ).cut hr).flux σ θ c ρ =
    eLpNorm (fun p => arrayNorm ((S.initial hr).RL p
      (((P.restrict hr.1 hr.2).signed σ θ).null.L p))) 2
        ((((P.restrict hr.1 hr.2).signed σ θ).face c).restrict
          {p | (S.initial hr).t p ∈ Icc ρ r}) := by
  have he : MeasurableEmbedding (S.prefixMap Ψ hr ∘
      (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → ChartPoint)) :=
    ((S.prefixMap_product Ψ hr).embedding.toHomeomorphOfSurjective
      (S.prefixMap_product Ψ hr).onto).measurableEmbedding
  rw [← P.prefix_face Ψ hr σ θ c,he.restrict_map,he.eLpNorm_map_measure]
  have hs : S.prefixMap Ψ hr ∘ (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → _) ⁻¹'
      {p | (S.initial hr).t p ∈ Icc ρ r} = {q | q.1.val ∈ Icc ρ r} := by
    ext q
    have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
    exact iff_of_eq (congrArg (· ∈ Icc ρ r) (S.prefixMap_time Ψ hr hz))
  rw [hs]
  exact congrArg (fun f => eLpNorm f 2 _) (funext fun q => congrArg arrayNorm
    (funext fun a => P.prefix_RL Ψ hr σ θ q a))

end Phases
end Curvature.Strategy
