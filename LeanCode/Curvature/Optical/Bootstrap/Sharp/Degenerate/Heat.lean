import Curvature.Optical.Bootstrap.Degenerate
import Curvature.Optical.Planar.Norms
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# Heat norms of the zero remainder

For the degenerate cases of `st:a16-sharp:main`, every heat block
is applied to a zero section. In the planar definition the chosen
joint representative is only fixed almost everywhere. The Hodge
version uses the specified Borel representative on all slices.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (Leaf SlabField Slab ListSpace basis components)
open Angular (Space)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (P₂ Pq_eq Admissible sample sample_ae dx timeNorm_congr)

variable {K s : ℝ} (p : Profiles)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

theorem zero_borel (s : ℝ) (r : ℕ) :
    Sharp.Interface.Borel (Slab.field (T := s) (0 : SlabField 0 r)) := by
  intro i
  simp only [Slab.field,Pi.zero_apply,map_zero]
  exact measurable_const

theorem zero_strong (r : ℕ) :
    StronglyMeasurable (fun z => components basis 0 r ((0 : SlabField 0 r) z)) := by
  simp only [Pi.zero_apply,map_zero]
  exact stronglyMeasurable_const

theorem zero_admissible (S : Slab K s) (r : ℕ) : Admissible S (0 : SlabField 0 r) := by
  refine .of_forall fun t => ?_
  simp only [Sharp.Interface.admissible,Sharp.Interface.entries,Slab.field,Pi.zero_apply,map_zero]
  exact MemLp.zero

theorem zero_planar_heat (S : Slab K s) (r : ℕ) : P₂ p S (0 : SlabField 0 r) = 0 := by
  have ha := zero_admissible S r
  have hs : ∀ᵐ t ∂Sharp.Interface.dt s, sample S (0 : SlabField 0 r) t = 0 := by
    filter_upwards [sample_ae S ha] with t ht
    apply Lp.ext
    refine ht.trans ?_
    simp only [Slab.entries,Pi.zero_apply,map_zero]
    exact (Lp.coeFn_zero _ _ _).symm
  rw [P₂,Pq_eq p 2 S ha]
  refine ENNReal.tsum_eq_zero.mpr fun j => ?_
  have hd : (fun t => dx p (S.leaves t) (sample S (0 : SlabField 0 r) t) j) =ᵐ[Sharp.Interface.dt s]
      (0 : Time s → ℝ≥0∞) := by
    filter_upwards [hs] with t ht
    rw [ht,dx,Sharp.Bands.heat_eq,map_zero,map_zero,enorm_zero]
    rfl
  rw [timeNorm_congr 2 hd,Sharp.HeatComparison.timeNorm]
  exact eLpNorm_zero

open Hodge.Comparison in
theorem zero_heat {H : Hodge.Setting s Space Space} (L : Hodge.Comparison H) (r : ℕ) :
    L.P0 p (0 : Time s × X → ListSpace r) = 0 := by
  have hv (j : ℕ) : L.output p (0 : Time s × X → ListSpace r) j = 0 := by
    funext t
    have hs : Fourier.ProductL2.slice (L.leaf t).P.μ (0 : Time s × X → ListSpace r) t = 0 :=
      Fourier.ProductL2.slice_of_ae (Lp.coeFn_zero _ _ _).symm
    rw [output,Hodge.Comparison.sample,hs]
    simp only [Hodge.Comparison.read,block,map_zero]
    rfl
  have ha : L.Mixed p (0 : Time s × X → ListSpace r) := by
    refine ⟨stronglyMeasurable_zero,.of_forall fun _ => MemLp.zero,fun j => ?_⟩
    rw [hv]
    exact stronglyMeasurable_zero
  rw [P0,if_pos ha]
  simp [hv]

end Curvature.Optical.Bootstrap.SharpEstimate
