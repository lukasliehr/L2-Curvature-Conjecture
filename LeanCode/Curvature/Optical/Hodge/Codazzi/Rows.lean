import Curvature.Optical.Hodge.Codazzi.Bridge

/-!
# Codazzi and torsion transport in the same frame

The two signed interior equations in `st:hodge:codazzi` have the same
curvature slot. Work first with their contractions in any orthonormal
basis at a single point. The basis need not be transported.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Sharp.Frame (Basis₂ SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X
local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "B₀" => finBasis ℝ (ℝ × E)

def curlTrace (F : SlabField 0 2) {z : ℝ × X} (hz : z ∈ C) (e : Basis₂) (v : X) :=
  ∑ j, (bilinear (G.spatial F hz.1 z.2 (e j)) (e j) v -
    bilinear (G.spatial F hz.1 z.2 v) (e j) (e j))

def betaOpen (z : ℝ × X) (ht : z.1 ∈ Ioo 0 s) (v : X) :=
  oneFormEquiv _ (G.d.interior.beta (G.point z ht)) (G.openLift z ht v).val

theorem codazzi_entry (ht : z.1 ∈ Ioo 0 s) (a b : X) :
    let l := G.openLift z ht
    G.d.ambient.smooth.four (G.point z ht) (l a).val (l b).val (l a).val
        (G.d.interior.L (G.point z ht)) =
      bilinear (G.spatial G.χ (inside ht).1 z.2 a) a b -
      bilinear (G.spatial G.χ (inside ht).1 z.2 b) a a -
      oneFormEquiv X (G.kappa z) b * bilinear (G.χ z) a a +
      oneFormEquiv X (G.kappa z) a * bilinear (G.χ z) b a := by
  letI := tangent_finite A₀ (G.point z ht)
  let l := G.openLift z ht
  have H := G.d.interior.codazzi_entry B₀ (G.point_domain ht) (l a) (l b)
  rw [G.spatial_chi_open ht,G.spatial_chi_open ht,G.kappa_open ht,G.kappa_open ht,
    G.chi_open ht,G.chi_open ht] at H
  exact H

theorem codazzi_row (ht : z.1 ∈ Ioo 0 s) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (i : Fin 2) :
    G.curlTrace G.χ (inside ht) e (e i) =
      -G.betaOpen z ht (e i) + G.τ z * oneFormEquiv X (G.kappa z) (e i) -
      oneFormEquiv X (G.dot G.χ G.kappa z) (e i) := by
  have H := G.d.interior.outgoing_trace (G.point_domain ht) (G.openLift_ortho ht he) i
  simp only [Basis.map_apply] at H
  change _ = -G.betaOpen z ht (e i) at H
  simp_rw [fun j => G.codazzi_entry ht (e j) (e i)] at H
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at H
  rw [curlTrace,G.dot_eq (inside ht) he,τ,G.tr_eq (inside ht) he,← H]
  simp_rw [mul_comm (oneFormEquiv X (G.kappa z) (e i))]
  have hh : (∑ j, oneFormEquiv X (G.kappa z) (e j) * bilinear (G.χ z) (e i) (e j)) =
      ∑ j, bilinear (G.χ z) (e i) (e j) * oneFormEquiv X (G.kappa z) (e j) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hh]
  abel

theorem torsion_row (ht : z.1 ∈ Ioo 0 s) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (v : X) :
    oneFormEquiv X (G.Dt G.zeta z) v =
      G.n z * (-G.betaOpen z ht v -
        ∑ j, bilinear (G.χ z) v (e j) *
          (oneFormEquiv X (G.zeta z) (e j) + oneFormEquiv X (G.kappaBar z) (e j))) := by
  letI := tangent_finite A₀ (G.point z ht)
  have hp := G.point_domain ht
  rw [G.Dt_zeta_open ht,G.d.interior.outgoing_torsion B₀ hp,map_sub,map_neg,
    LinearMap.sub_apply,LinearMap.neg_apply,G.d.interior.screen.dot_dual hp _ _ (G.openLift z ht v),
    (G.d.interior.screen.validAt hp).sharpLeft_sum (G.openLift_ortho ht he),map_sum]
  refine congrArg (G.n z * ·) (congrArg (-G.betaOpen z ht v - ·) (Finset.sum_congr rfl fun j _ => ?_))
  rw [map_smul,smul_eq_mul,Basis.map_apply,G.chi_open ht,Negative.zetaBar,
    Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add,map_add,LinearMap.add_apply,
    G.zeta_open ht,G.kappaBar_open ht]

end Curvature.Optical.Hodge.Geometry
