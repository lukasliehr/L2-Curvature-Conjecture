import Curvature.Optical.Hodge.Codazzi.Leibniz

/-!
# Cancellation of the signed curvature component

The lapse derivative in K changes κ into κ̅. The outgoing torsion
equation has the same beta term, so their difference gives
`st:hodge:codazzi` on all interior sections.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X

theorem curl_K (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (u : X) :
    G.curlTrace G.K hz e u = G.n z * (G.curlTrace G.χ hz e u +
      oneFormEquiv X (G.dot G.χ G.v z) u - G.τ z * oneFormEquiv X (G.v z) u) := by
  rw [curlTrace,curlTrace,G.dot_eq hz he,τ,G.tr_eq hz he,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := G.P.χ_symm (G.on_face hz) (e i) u
  rw [G.spatial_K hz,G.spatial_K hz,G.dn_eq hz,G.dn_eq hz]
  rw [show bilinear (G.χ z) (e i) u = _ from h]
  ring

theorem dot_K (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (u : X) :
    oneFormEquiv X (G.dot G.K G.zeta z) u =
      G.n z * ∑ j, bilinear (G.χ z) u (e j) * oneFormEquiv X (G.zeta z) (e j) := by
  rw [G.dot_eq hz he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show bilinear (G.K z) u (e i) =
    G.n z * bilinear (G.χ z) u (e i) from SectionCurl.K_apply _ _ _ _,mul_assoc]

theorem torsionQ_open (ht : z.1 ∈ Ioo 0 s) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (u : X) :
    oneFormEquiv X (G.torsionQ z) u = G.n z * (-G.betaOpen z ht u -
      oneFormEquiv X (G.dot G.χ G.kappaBar z) u + G.τ z * oneFormEquiv X (G.kappaBar z) u) := by
  have hz := inside ht
  rw [G.torsionQ_apply,G.torsion_row ht he,G.dot_K hz he,G.tr_K hz,G.dot_eq hz he]
  simp only [mul_add,Finset.sum_add_distrib]
  ring

theorem codazzi_basis (ht : z.1 ∈ Ioo 0 s) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (i : Fin 2) :
    G.curlTrace G.K (inside ht) e (e i) = oneFormEquiv X (G.torsionQ z) (e i) := by
  have hz := inside ht
  rw [G.curl_K hz he,G.codazzi_row ht he,G.torsionQ_open ht he,G.dot_eq hz he,
    G.dot_eq hz he,G.dot_eq hz he]
  simp only [kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem codazzi_open (ht : z.1 ∈ Ioo 0 s) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (v : X) :
    G.curlTrace G.K (inside ht) e v = oneFormEquiv X (G.torsionQ z) v := by
  have hb (i : Fin 2) := G.codazzi_basis ht he i
  simp only [G.curlTrace_eq (inside ht) he,divergence] at hb ⊢
  rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,← mul_sub,hb]

end Curvature.Optical.Hodge.Geometry
