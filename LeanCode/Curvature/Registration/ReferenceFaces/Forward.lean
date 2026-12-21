import Curvature.Registration.ReferenceSlab

/-!
# Phase coordinates as open chart germs at both caps

The ambient angular gradient is the image of the round gradient
under the differential of the sphere inclusion. For a fixed angle
the dependence on the angular covector is linear.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Angular (Sphere tangentIncl)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {terminal : Bool} {R : UnitSlab terminal}
    (P : UnitPhase R) (θ : Sphere)

def spatial (p : R.M) := P.u θ p • (θ : X) + angularGradient (fun w => P.u w p) θ

theorem spatial_eq (s : R.J) (p : R.Slice s) :
    P.spatial θ p.val = P.chart θ s p := (P.chart_eq θ s p).symm

theorem spatial_pair (p : R.M) : ⟪(θ : X),P.spatial θ p⟫ = P.u θ p := by
  let r : R.J := ⟨R.τ p,R.slab.values p⟩
  let y : R.Slice r := ⟨p,rfl⟩
  exact (congrArg (fun z => ⟪(θ : X),z⟫) (P.spatial_eq θ r y)).trans (P.chart_value θ r y)

def angleMap (θ : Sphere) : ((E₂ × E₄) →L[ℝ] ℝ) →L[ℝ] X :=
  let L : TangentSpace (𝓡 2) θ →L[ℝ] E₂ × E₄ :=
    (ContinuousLinearMap.inl ℝ E₂ E₄).comp (chartD (𝓡 2) θ θ)
  let B := (Coarea.Polar.roundMetric θ).inverse
  LinearMap.toContinuousLinearMap
    { toFun := fun f => tangentIncl θ (B (f.comp L))
      map_add' := by
        intro f g
        rw [ContinuousLinearMap.add_comp,map_add,map_add]
      map_smul' := by
        intro r f
        rw [ContinuousLinearMap.smul_comp,map_smul,map_smul]
        rfl }

theorem angular_formula {p a : R.M} (hp : p ∈ (extChartAt A a).source)
    {F : E₂ × E₄ → ℝ} {D : Set (E₂ × E₄)}
    (hF : ScalarRepresentative ((𝓡 2).prod A) (Function.uncurry P.u) (θ,a) (θ,p) F D) :
    angularGradient (fun w => P.u w p) θ =
      angleMap θ (fderiv ℝ F (extChartAt (𝓡 2) θ θ,extChartAt A a p)) := by
  let J := fun w : E₂ => (w,extChartAt A a p)
  have hc : ContDiff ℝ ∞ J := contDiff_id.prodMk contDiff_const
  have hm := hF.mem
  rw [extChartAt_prod] at hm
  have H : ScalarRepresentative (𝓡 2) (fun w => P.u w p) θ θ (F ∘ J) (J ⁻¹' D) := by
    refine ⟨hF.isOpen.preimage hc.continuous,hm,hF.smooth.comp hc.contDiffOn
      (mapsTo_preimage _ _),fun w hw hz => ?_⟩
    have hu := hF.agrees (w,p)
    rw [extChartAt_prod] at hu
    exact hu ⟨hw,hp⟩ hz
  have hD := ((hF.smooth.contDiffAt (hF.isOpen.mem_nhds hm)).differentiableAt (by simp))
  change DifferentiableAt ℝ F (J (extChartAt (𝓡 2) θ θ)) at hD
  have hJ : HasFDerivAt J (ContinuousLinearMap.inl ℝ E₂ E₄) (extChartAt (𝓡 2) θ θ) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  rw [angularGradient,gradient,H.deriv (mem_extChartAt_source θ) H.mem,
    (hD.hasFDerivAt.comp _ hJ).fderiv]
  rfl

theorem spatial_extension (p a : R.M) (hp : p ∈ (extChartAt A a).source) :
    ∃ (F : E₄ → X) (U : Set E₄), IsOpen U ∧ extChartAt A a p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ q ∈ (extChartAt A a).source, extChartAt A a q ∈ U →
        F (extChartAt A a q) = P.spatial θ q := by
  obtain ⟨f,D,H⟩ := P.smooth_extension (θ,p) (θ,a)
    (by rw [extChartAt_prod]; exact ⟨mem_extChartAt_source θ,hp⟩)
  let J := fun y : E₄ => (extChartAt (𝓡 2) θ θ,y)
  have hc : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
  have hm := H.mem
  rw [extChartAt_prod] at hm
  let G := fun y => f y • (θ : X) + angleMap θ (fderiv ℝ f y)
  have hg : ContDiffOn ℝ ∞ G D := (H.smooth.smul contDiffOn_const).add
    ((angleMap θ).contDiff.comp_contDiffOn (H.smooth.fderiv_of_isOpen H.isOpen (by simp)))
  refine ⟨G ∘ J,J ⁻¹' D,H.isOpen.preimage hc.continuous,hm,
    hg.comp hc.contDiffOn (mapsTo_preimage _ _),fun q hq hu => ?_⟩
  have Hq : ScalarRepresentative ((𝓡 2).prod A) (Function.uncurry P.u) (θ,a) (θ,q) f D :=
    ⟨H.isOpen,by rw [extChartAt_prod]; exact hu,H.smooth,H.agrees⟩
  have he := Hq.agrees (θ,q) (by rw [extChartAt_prod]; exact ⟨mem_extChartAt_source θ,hq⟩) Hq.mem
  rw [extChartAt_prod] at he
  exact congrArg₂ (· + ·) (congrArg (· • (θ : X)) he) (P.angular_formula θ hq Hq).symm

end Curvature.Registration.UnitPhase
