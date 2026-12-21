import Curvature.Registration.Family.Member
import Curvature.Registration.Family.Cylinder

/-!
# Euclidean norms in the full normal labels

For `st:fd195-2:budgets` and `jet:trace`, the normal chart has density
bounded below by Λ^(-3/2) on every slice. We transfer the full
array at once and keep the exact factor for each exponent.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Base

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι]

abbrev coord := Family.cylinder I.cap.B I.G I.size

def labelLength (U : ι → I.cap.R.M → Mat) (z : Model) :=
  I.cap.R.arrayLength U (I.cap.R.Y z)

theorem label_norm (U : ι → I.cap.R.M → Mat) (t : I.cap.R.J) (q : ℝ≥0∞) :
    eLpNorm (fun x => I.labelLength U (t.val,x)) q (I.coord.μ t.val) =
      I.cap.R.arraySize U t q := by
  have he : MeasurableEmbedding (I.cap.B.R.label t) := (I.cap.R.label t).toHomeomorph.measurableEmbedding
  rw [UnitSlab.arraySize,← Family.coordMeasure I.cap.B I.G I.size t,
    he.eLpNorm_map_measure]
  rfl

variable (t : I.cap.R.J) (U : ι → I.cap.R.M → Mat)

theorem volume_le :
    (volume : Measure X) ≤ ENNReal.ofReal (F.Λ ^ (3/2:ℝ)) • I.coord.μ t.val := by
  have h := F.Λ_pos
  rw [SpatialCap.Cylinder.μ,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine (withDensity_one (μ := (volume : Measure X))).symm.le.trans (withDensity_mono ?_)
  filter_upwards with x
  have he : F.Λ ^ (-(3:ℝ)/2) ≤ I.coord.ρ (t.val,x) :=
    (I.coord.density_bounds (z := (t.val,x)) ⟨t.property,trivial⟩).1
  rw [neg_div,Real.rpow_neg h.le] at he
  change 1 ≤ ENNReal.ofReal (F.Λ ^ (3/2:ℝ)) * ENNReal.ofReal (I.coord.ρ (t.val,x))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,mul_comm]
  exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ (by positivity)).mp he)

theorem euclidean_norm (q : ℝ≥0∞) :
    eLpNorm (fun x => I.labelLength U (t.val,x)) q volume ≤
      ENNReal.ofReal (F.Λ ^ ((3/2:ℝ) * (1/q).toReal)) * I.cap.R.arraySize U t q := by
  have hl := F.Λ_pos
  rw [← I.label_norm U t q,Real.rpow_mul hl.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg]
  exact (eLpNorm_mono_measure _ (I.volume_le t)).trans (eLpNorm_smul_measure_le _ _ _ _)

theorem euclidean_six :
    eLpNorm (fun x => I.labelLength U (t.val,x)) 6 volume ≤
      ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) * I.cap.R.arraySize U t 6 := by
  have h := I.euclidean_norm t U 6
  norm_num [ENNReal.toReal_div] at h
  exact h

theorem euclidean_two :
    eLpNorm (fun x => I.labelLength U (t.val,x)) 2 volume ≤
      ENNReal.ofReal (F.Λ ^ (3/4:ℝ)) * I.cap.R.arraySize U t 2 := by
  have h := I.euclidean_norm t U 2
  norm_num [ENNReal.toReal_div] at h
  exact h

theorem euclidean_q :
    eLpNorm (fun x => I.labelLength U (t.val,x)) (42/13) volume ≤
      ENNReal.ofReal (F.Λ ^ (13/28:ℝ)) * I.cap.R.arraySize U t (42/13) := by
  have h := I.euclidean_norm t U (42/13)
  norm_num [ENNReal.toReal_div] at h
  exact h

end Curvature.Registration.Family.Base
