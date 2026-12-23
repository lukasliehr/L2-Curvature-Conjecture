import Curvature.Optical.Massive.Slice
import Curvature.Optical.MassiveShear.CapBounds
import Curvature.Optical.MassiveShear.Comparable

/-!
# Prepared faces for the differentiated split

Definition `st:a19-massive-shear:setting`. The smallness threshold and the constants of the shifted
inverses of the two block operators are chosen for `K` and the common Fourier cutoff before any
cut. A prepared family is a smooth oriented maximal vacuum product with an increasing-time phase,
global optical coordinates, the exterior bounds and one framed chart of each face, with the
hypotheses 1 to 5 for the same `K`, `h` and `η`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open Massive (Small atTime block₁ block₂ clifford₁ clifford₂)
open Massive.Graph (graphCost)
open Massive.Slice.Transfer (OnSlices)
open Sharp (Cutoff X)

/-- The smallness threshold `c_s` of the block operators at the comparison constant `K`, with the
graph constant and the constant of the shifted inverses at the input orders 0 and 1/2. It lies
within the threshold `(2K)⁻¹` of the products. -/
structure Thresholds (K : ℝ) where
  c : ℝ
  C : ℝ
  B : ℝ
  pos : 0 < c
  le : c ≤ (2*K)⁻¹
  one_C : 1 ≤ C
  one_graph : 1 ≤ graphCost C
  one_B : 1 ≤ B
  first : OnSlices K c C B block₁ clifford₁
  second : OnSlices K c C B block₂ clifford₂

/-- The thresholds exist for every cutoff and every `K ≥ 1`. -/
theorem Thresholds.exists (χ : Cutoff) {K : ℝ} (hK : 1 ≤ K) : Nonempty (Thresholds K) := by
  obtain ⟨c,C,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := Massive.Slice.operators χ hK
  exact ⟨⟨c,C,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The estimate `‖G‖_{H¹} ≤ C(‖𝔻_jG‖₂ + ‖G‖₂)` on the domain of the block operators, which are
the cases `T.first` and `T.second`. -/
theorem domain_estimate {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {A : Massive.Block W} {hA : A.Clifford}
    {K c C B h η : ℝ} (H : OnSlices K c C B A hA) (P : Small K h η) (hs : h + η ≤ c)
    (u : A.gradGraph P.toPlane) :
    ‖u‖ ≤ graphCost C * (‖A.include₁ P.toPlane u‖ + ‖Massive.Graph.operator A P u‖) := by
  obtain ⟨M,hM⟩ := H P hs
  exact (inv_mul_le_iff₀ (zero_lt_one.trans_le Massive.Graph.graphCost_one)).mp
    (hM.graph.bounds u).1

/-- A prepared family of faces on `[0,S]` of size `η`. -/
structure Prepared (K : ℝ) (T : Thresholds K) (prof : Heat.Profiles) (S h η : ℝ) extends
    Geometry S where
  one : 1 ≤ K
  ray : h ∈ Icc 0 1
  size : η ∈ Icc 0 1
  small : h + η ≤ min T.c (2*K)⁻¹
  coordinates : toGeometry.Coordinates
  exterior : toGeometry.Exterior
  face : ∀ (v : ℝ) (θ : Sphere), Face toGeometry v θ
  bounds : ∀ v θ, (face v θ).Bounds K h η prof

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere)

include D in
theorem K_pos : 0 < K := zero_lt_one.trans_le D.one

include D in
theorem small_c : h + η ≤ T.c := D.small.trans (min_le_left _ _)

/-- The section `P_{t,v,ω}` as a comparable plane within the thresholds. -/
def plane (t : Time S) : Small K h η :=
  ⟨⟨atTime (D.face v θ).setting t,(D.bounds v θ).slices t⟩,(D.bounds v θ).small⟩

end Prepared
end Curvature.Optical.MassiveShear
