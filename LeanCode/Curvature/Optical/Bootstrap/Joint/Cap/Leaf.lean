import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Optical.Planar.Besov

/-!
# The cap heat bound on the same initial leaf

For step 4 of `st:fd112-2:mass`, the heat sum in the prefix
uses coordinate volume after applying the area operators. Enlarging
a leaf's comparison index leaves this sum unchanged.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Cap

open Sharp (X Cutoff)
open Sharp.Frame (Leaf)
open Heat (Profiles)
open Heat.Parameter (Lists)
open Planar.Bands (fixedHeat fixedRealFourier comparisonCost)
open Blocks (coordinate dy)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K K₀ : ℝ} {a b : ℝ≥0∞} {r : ℕ} (p : Profiles)

theorem same_coordinate (L : Leaf K₀ a) (R : Leaf K b) (hg : L.P.g = R.P.g)
    (he : L.e = R.e) (F : Field r) : coordinate p L F = coordinate p R F := by
  rcases L with ⟨⟨_,g,_,_,_⟩,e,_,_,_⟩
  rcases R with ⟨⟨_,g',_,_,_⟩,e',_,_,_⟩
  change g = g' at hg
  change e = e' at he
  subst g' e'
  rfl

theorem dy_eq (L : Leaf K) (u : L.Pivot r) :
    dy p L (L.read r u) = fixedHeat p L u := by
  refine tsum_congr fun j => ?_
  rw [Planar.Bands.dx,Sharp.Bands.heat_eq,Sharp.Bands.read_op]
  rfl

theorem comparison (C : Cutoff) (L : Leaf K) (hL : L.density) (F : Field r)
    (hF : coordinate p L F < ⊤) :
    ∃ v : Lists (0+r), ⇑v =ᵐ[volume] L.list F ∧
      fixedRealFourier C v ≤ ENNReal.ofReal (comparisonCost K (0+r) p) * coordinate p L F := by
  have hm : MemLp (L.list F) 2 L.P.μ := by
    by_contra hn
    rw [coordinate,Blocks.size,dif_neg hn] at hF
    exact lt_irrefl _ hF
  refine ⟨L.read _ (hm.toLp _),(L.read_ae _ _).trans (L.P.ae_iff.mp hm.coeFn_toLp),?_⟩
  rw [coordinate,Blocks.size,dif_pos hm,dy_eq]
  exact (Planar.Besov.fixed p C L hL _).2

end Curvature.Optical.Bootstrap.Joint.Cap
