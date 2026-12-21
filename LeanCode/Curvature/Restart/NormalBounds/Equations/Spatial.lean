import Curvature.Restart.NormalBounds.Equations.Joint
import Curvature.WaveAtlas.Constraints
import Curvature.Geometry.Background.Calculus

/-!
# The scalar constraint and the momentum equation in end coordinates

Retain the same spatial chart on the initial labels. The actual
maximal datum on the labels gives the divergence identity. The
ambient product equation uses the scalar Hessian for that same
metric.
-/

open Set Filter IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)
open ClassicalLapse (EndData)
open Weighted (exterior)
open Restart.Exterior (Joint Evolution Terminal Slice kNormSq kSquare nHess)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) (H : EndData D)
    {b Λ A : ℝ}


open RicciCoordinates (Γ part)

namespace EndEquations

theorem hessian (s : J) {x : X} (hx : x ∈ H.Φ.target) (i j : Fin 3) :
    NormalEvolution.hessian (d.product.G H.Φ) (d.product.n H.Φ) (s.val,x) i j =
      nHess (d.endG H s.val) (d.endN H s.val) i j x := by
  let G := d.product.metric s.val
  let n := d.endN H s.val
  have hm := d.product.riemannian d.space s
  have hs : ContDiffOn ℝ ∞ n H.Φ.target :=
    d.product.lapse_smooth d.space H.atlas s.val s.property
  have hn := (hs.contDiffAt (H.Φ.open_target.mem_nhds hx)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he : part i (part j n) x = fderiv ℝ (fderiv ℝ n) x (axis i) (axis j) :=
    (GeometryBackground.mixed_second hn (axis i) (axis j)).1
  rw [d.product.hessian_coefficients d.space H.atlas
    (z := (s.val,x)) ⟨s.property,hx⟩ i j]
  change Chart.scalarHessian (Atlas.coefficients H.Φ G) n x (axis i) (axis j) =
    nHess (metricMatrix H.Φ G) n i j x
  rw [nHess,he,Chart.scalarHessian,Chart.oneFormD_apply]
  congr 1
  let v := Chart.christoffel (Atlas.coefficients H.Φ G) x (axis i) (axis j)
  change fderiv ℝ n x v = _
  conv_lhs => rw [← (RicciCoordinates.basis 3).sum_repr v,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RicciCoordinates.Γ_chart (Harmonic.metricMatrix_two hm H.atlas)
    (Harmonic.smooth_metricMatrix hm H.atlas) hx,Harmonic.field_metricMatrix,
    map_smul,smul_eq_mul,RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  rfl

theorem normSq (s : J) {x : X} (hx : x ∈ H.Φ.target) :
    kNormSq (d.endG H s.val) (d.endK H s.val) x =
      Initial.normSq (d.product.riemannian d.space s)
        (d.product.second d.space s.val) (H.Φ.symm x) := by
  obtain ⟨p,hp,rfl⟩ := H.Φ.surjOn hx
  rw [H.Φ.left_inv hp]
  exact WaveAtlas.Constraints.normSq_eq (d.labelledDatum s) H.atlas hp

theorem lapse_equation (s : J) {x : X} (hx : x ∈ H.Φ.target) :
    ∑ i, ∑ j, (d.endG H s.val x)⁻¹ i j * nHess (d.endG H s.val) (d.endN H s.val) i j x =
      d.endN H s.val x * kNormSq (d.endG H s.val) (d.endK H s.val) x := by
  have hz : (s.val,x) ∈ J.carrier ×ˢ H.Φ.target := ⟨s.property,hx⟩
  have hc := (d.product.laplacian_spatial d.space H.atlas hz).trans (d.maximal_lapse s (H.Φ.symm x))
  rw [normSq d H s hx]
  simp_rw [← hessian d H s hx]
  exact hc

theorem momentum (s : J) {x : X} (hx : x ∈ H.Φ.target) (j : Fin 3) :
    let G := d.endG H s.val
    let L := d.endK H s.val
    (∑ i, ∑ a, (G x)⁻¹ i a * (part i (fun y => L y a j) x -
      ∑ l, (Γ G l i a x * L x l j + Γ G l i j x * L x a l))) = 0 := by
  intro G L
  have hh : Einstein.ConstraintFields.divergence G L j x = 0 :=
    WaveAtlas.Constraints.divergence_zero (d.labelledDatum s) H.atlas H.Φ.open_target
      Subset.rfl (fun _ _ => rfl) (fun _ _ => rfl) hx j
  simp only [Einstein.ConstraintFields.divergence,Einstein.ConstraintFields.covariant,
    sub_sub] at hh
  simp only [Finset.sum_add_distrib]
  exact hh

end EndEquations
end Curvature.Development
