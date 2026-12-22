import Curvature.Optical.Bootstrap.Resolvent.Comparison.Words
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear
import Curvature.Optical.Bootstrap.Blocks.Norms
import Curvature.Optical.Bootstrap.GraphSource.Paths

/-!
# From continuous Fourier paths to the two heat norms

In step 4 of `st:fd112-2:mass`, joint measurability and continuous
representatives on the closed interval suffice to retain all time
slices in the heat supremum. For the gradient output, the first
slot of the list is the derivative index. This rearrangement has
norm one on the full real lists.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff realProject slab)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive (Admissible Xq Xq_eq heatCost)
open Massive.EnergyProduct (restrict)
open Sobolev (L2Class Gradient)
open Resolvent (mixed gradientWords mixed_map)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

namespace Cap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : PlaneEvent → E}

theorem transfer (D : E →L[ℝ] ListSpace r) (hd : ‖D‖ ≤ 1)
    (hm : AEStronglyMeasurable f (slab s)) (hf : ClassicalPath (s := s) f) :
    mixed C s f ≤ A.besov f ∧
    A.comparison.B0 p (restrict s (D ∘ f)) ≤
      ENNReal.ofReal (heatCost (massiveCost K₀) r p) * A.besov f := by
  obtain ⟨u,hu,he⟩ := hf
  have ha : Admissible .sup (restrict s f) u :=
    ⟨hm.comp_quasiMeasurePreserving (Planar.Bands.restrict_measure s).quasiMeasurePreserving,
      by simp,fun _ => he⟩
  have hx : Xq C .sup (restrict s f) = A.besov f := by
    rw [Xq_eq C ha]
    exact tsum_congr (Blocks.literal C A.duration hu he)
  rw [← hx]
  refine ⟨Blocks.two_le_sup C A.family.time.2 ha,
    (A.massive.heat_B0 A.small p C (ha.map D)).2.2.trans (mul_le_mul_right ?_ _)⟩
  rw [Xq_eq C (ha.map D),Xq_eq C ha]
  refine ENNReal.tsum_le_tsum fun i => iSup_mono fun t => ?_
  dsimp only
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Massive.Arrays.project_map_norm C D i (u t)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hd))

end Cap

theorem gradient_heat {g : PlaneEvent → Gradient 2 (ListSpace r)}
    (hg : StronglyMeasurable g) (hp : mixed C s g < ⊤) :
    A.comparison.P0 p (restrict s (gradientWords r ∘ g)) ≤
      ENNReal.ofReal (heatCost (massiveCost K₀) (r+1) p) * mixed C s g := by
  let D := (gradientWords r).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ‖D‖ ≤ 1 :=
    D.opNorm_le_bound zero_le_one fun v => ((gradientWords r).norm_map v).trans_le (one_mul _).symm.le
  have hb : Xq C .two (restrict s (gradientWords r ∘ g)) ≤ mixed C s g :=
    (mixed_map C s D g).trans (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hd))
  have hm : StronglyMeasurable (restrict s (gradientWords r ∘ g)) :=
    ((gradientWords r).continuous.comp_stronglyMeasurable hg).comp_measurable
      (Planar.Bands.restrict_measure s).measurable
  exact (Blocks.P0_le A hm (hb.trans_lt hp)).trans (mul_le_mul_right hb _)

end Curvature.Optical.Bootstrap.Joint
