import Curvature.Regional.Interior.Region
import Curvature.Regional.Balance.Basic

/-!
# Normal product as a relative Bel comparison chart

For `st:fd188-2:interior`, the ambient manifold is the same terminal
unit reference solution. The parameter domain excludes the lower time
face and contains the requested part of the upper one. Every
differential here acts on all four ambient slots.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)


def belCoordinates : PartialEquiv Model I.cap.R.M where
  toFun := I.cap.R.Y
  invFun := I.cap.R.normalReadout
  source := I.belRegion.O
  target := I.cap.R.normalReadout ⁻¹' I.belRegion.O
  map_source' _ hz := by
    rw [mem_preimage,I.cap.R.normalReadout_Y (I.bel_sub hz)]
    exact hz
  map_target' _ hz := hz
  left_inv' _ hz := I.cap.R.normalReadout_Y (I.bel_sub hz)
  right_inv' _ _ := I.cap.R.Y_normalReadout _

theorem bel_target : IsOpen I.belCoordinates.target := by
  have he : I.belCoordinates.target = I.cap.R.normalReadout ⁻¹' I.belShape.W := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ => (I.cap.R.normalReadout_mem x).1.2⟩⟩
  rw [he]
  exact I.bel_open.preimage I.cap.R.normalReadout_smooth.continuous

theorem Y_germ {z : Model} (hz : z ∈ I.belRegion.O) (a : I.cap.R.M)
    (ha : I.cap.R.Y z ∈ (extChartAt L a).source) :
    Coarea.ExtendsAt ∞ I.belRegion.O z (extChartAt L a ∘ I.cap.R.Y) := by
  let χ := chartAt X z.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ X := chart_mem_maximalAtlas _
  obtain ⟨C,hC⟩ := I.cap.R.product.chart χ hχ z.1 (I.bel_sub hz).1 z.2
    (mem_chart_source _ _) a ha
  exact ⟨C.f,C.D,C.isOpen,hC,C.smooth,fun y hy =>
    C.agrees y.1 (I.bel_sub hy.1).1 y.2 (mem_univ _) hy.2⟩

def belChart : Regional.Balance.Chart I.cap.R I.belRegion where
  e := I.belCoordinates
  source := rfl
  target_open := I.bel_target
  smooth := I.cap.R.Y_smooth.mono I.bel_sub
  inverse := I.cap.R.normalReadout_smooth.contMDiffOn
  germs _ := I.Y_germ
  clock z hz := I.cap.R.Y_time (I.bel_sub hz).1 z.2
  metric := by
    intro z hz u v
    change I.cap.R.g (I.cap.R.Y z) (mfderivWithin D₄ L I.cap.R.Y I.belRegion.O z u)
      (mfderivWithin D₄ L I.cap.R.Y I.belRegion.O z v) = I.cap.R.coordMetric z u v
    rw [← I.cap.R.frame_eq_on I.belRegion.unique I.bel_sub hz]
    rfl
  lapse _ _ := rfl
  observer := by
    intro z hz
    change mfderivWithin D₄ L I.cap.R.Y I.belRegion.O z (I.cap.R.coordT z) = I.cap.R.T (I.cap.R.Y z)
    rw [← I.cap.R.frame_eq_on I.belRegion.unique I.bel_sub hz]
    exact I.cap.R.coordT_push (I.bel_sub hz)

theorem belChart_dY {z : Model} (hz : z ∈ I.belRegion.O) :
    I.belChart.dY z = I.cap.R.frame z.1 z.2 :=
  (I.cap.R.frame_eq_on I.belRegion.unique I.bel_sub hz).symm

theorem belChart_D : I.belChart.D = I.D :=
  congrArg (I.cap.R.Y '' ·) I.bel_omega

end Curvature.Registration.Family.Base
