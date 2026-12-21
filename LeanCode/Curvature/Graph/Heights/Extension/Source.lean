import Curvature.Graph.Heights.Extension.Measure

/-!
# Bounded linear extension of the local source

The well-definedness argument in Step 1 of `st:fd030-3:heights`
uses a.e. equivalence in the actual chart and the geometric measure.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Weighted (LocalSobolev Region vol)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_smooth read_contDiff)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


def liftSource (_hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)
    (u : Lp ℝ 4 P.μ) : d.atlas.Y δ :=
  d.atlas.toY δ ((P.source_bound D d hc δ).choose_spec.2 u).1

theorem liftSource_ae (u : Lp ℝ 4 P.μ) :
    d.atlas.yRepr δ (P.liftSource D hd d hc u) =ᵐ[d.atlas.μ] P.extend u :=
  d.atlas.y_repr δ _

def sourceLinear (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ) :
    Lp ℝ 4 P.μ →ₗ[ℝ] d.atlas.Y δ where
  toFun := P.liftSource D hd d hc
  map_add' u v := by
    have hu := P.liftSource_ae D hd d hc
    refine d.atlas.y_ext δ ((hu (u+v)).trans ((P.extend_congr hg (Lp.coeFn_add u v)).trans ?_))
    have he : P.extend (⇑u + ⇑v) = P.extend u + P.extend v := by
      ext y
      by_cases hy : y ∈ P.patch
      · simp only [P.extend_on _ hy,Pi.add_apply]
      · simp [P.extend_off _ hy]
    rw [he]
    exact ((hu u).add (hu v)).symm.trans (d.atlas.y_add δ _ _).symm
  map_smul' t u := by
    have hu := P.liftSource_ae D hd d hc
    refine d.atlas.y_ext δ ((hu (t • u)).trans ((P.extend_congr hg (Lp.coeFn_smul t u)).trans ?_))
    have he : P.extend (t • ⇑u) = t • P.extend u := by
      ext y
      by_cases hy : y ∈ P.patch
      · simp only [P.extend_on _ hy,Pi.smul_apply]
      · simp [P.extend_off _ hy]
    rw [he]
    exact ((hu u).const_smul t).symm.trans (d.atlas.y_smul δ _ _).symm

def source (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ) :
    Lp ℝ 4 P.μ →L[ℝ] d.atlas.Y δ :=
  (P.sourceLinear D hd d hc).mkContinuous (P.source_bound D d hc δ).choose.toReal fun u => by
    have h := (d.atlas.y_norm_of_ae δ _ (P.liftSource_ae D hd d hc u)).trans_le
      ((P.source_bound D d hc δ).choose_spec.2 u).2
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (P.source_bound D d hc δ).choose_spec.1.ne enorm_ne_top) h
    rw [ENNReal.toReal_mul,toReal_enorm,toReal_enorm] at hh
    exact hh

theorem source_ae (u : Lp ℝ 4 P.μ) :
    d.atlas.yRepr δ (P.source D hd d hc u) =ᵐ[d.atlas.μ] P.extend u :=
  P.liftSource_ae D hd d hc u

end Curvature.Graph.Heights.Ball
