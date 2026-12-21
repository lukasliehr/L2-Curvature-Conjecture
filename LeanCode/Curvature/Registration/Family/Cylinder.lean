import Curvature.Registration.Family.Cylinder.Comparison
import Curvature.Registration.Family.Cylinder.Connection
import Curvature.Registration.Family.Cylinder.Volume
import Curvature.Registration.Family.Fields.Bounds

/-!
# Comparison configurations on the registered strips

Field (ii) in Definition 125.5 (`st:fm188-1:family`) and Theorem
125.13 (`st:a2-registered-family:windows`). All frame components
and both full phase families come from the supplied signed witness.
The connection bound uses its entire slice budget before restricting
to the coordinate ball. The numerical comparisons are needed here
only when constructing a family.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace Family

variable {K v₀ η M : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    (B : SignedWitness true M η) {ψ : StripCap W B.R}
    (G : FamilyGeometry W F B.R ψ) (hs : F.C' * η ∈ Ioc (0:ℝ) 1)

theorem connection_length {z : Model} (hz : z ∈ (G.capParameters hs).K) :
    (cylinder B G hs).length z = B.R.arrayLength B.R.C.A (B.R.Y z) := by
  simp only [SpatialCap.Cylinder.length,A_eq B G hs hz,UnitSlab.arrayLength]

theorem small (hC : M ≤ F.C') : (cylinder B G hs).Small := by
  intro t ht
  let s : B.R.J := ⟨t,ht⟩
  let μ := (cylinder B G hs).μ t
  let U := ball (0:X) F.R₂
  let f := B.R.arrayLength B.R.C.A ∘ B.R.j s
  have he : (fun x => (cylinder B G hs).length (t,x)) =ᵐ[μ.restrict U]
      f ∘ B.R.label s :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx =>
      connection_length B G hs (z := (t,x)) ⟨ht,hx⟩
  have hm : MeasurableEmbedding (B.R.label s) := (B.R.label s).toHomeomorph.measurableEmbedding
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right hs.1.le (zero_lt_one.trans_le F.C'_ge)
  have hh : eLpNorm f 6 (B.R.μ s) ≤ ENNReal.ofReal (F.C' * η) :=
    (B.bounds.fullA_six s).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hη))
  rw [← coordMeasure B G hs s,hm.eLpNorm_map_measure] at hh
  exact (eLpNorm_congr_ae he).trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hh)

def comparison (hM : 1 ≤ M) (hΛ : M ≤ F.Λ) (hC : M ≤ F.C') : Comparison B G hs := by
  let C := cylinder B G hs
  have hT : EqOn C.T B.R.coordT (G.capParameters hs).K :=
    fun _ hz => T_eq B G hs ((G.capParameters hs).subset hz)
  exact {
    faces := fun i => (B.phases i).faceChart C rfl hT rfl (B.bounds.phase i) hM hΛ
    face_v := fun _ _ _ => rfl
    face_y := fun i θ v _ hz =>
      (B.phases i).faceChart_y C rfl hT rfl (B.bounds.phase i) hM hΛ θ v hz
    face_L := fun i θ v _ hz =>
      (B.phases i).faceChart_L C rfl hT rfl (B.bounds.phase i) hM hΛ θ v hz
    face_level := fun i => (B.phases i).faceChart_level C rfl hT rfl (B.bounds.phase i) hM hΛ
    face_section := fun i => (B.phases i).faceChart_section C rfl hT rfl (B.bounds.phase i) hM hΛ
    small := small B G hs hC }

end Family
end Curvature.Registration
