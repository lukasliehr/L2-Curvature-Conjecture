import Curvature.Optical.Hodge.Codazzi.Components

/-!
# Continuity of the weighted Codazzi equation at both time faces

Use the fixed Cartesian contraction and the continuous within-time
derivative of each coordinate component. No area orientation or
global ellipticity ratio is needed.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis Basis₂)
open SectionCurl.Commutator (D T D_smooth nablaK)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem inverse_continuous (i j : Fin 2) :
    ContinuousOn (fun z => G.P.G z i j) C := by
  let g (z : C) := G.gram z.val
  have hc : Continuous g := by
    refine continuous_matrix fun k l => ?_
    simp only [g,gram_apply]
    exact (G.γ_smooth.continuousOn.restrict.clm_apply continuous_const).clm_apply continuous_const
  have hi : Continuous (fun z => (g z)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun z =>
      (continuousAt_matrix_inv (g z) ?_).comp hc.continuousAt
    have hp : (g z).det ≠ 0 := (G.det_pos z.property).ne'
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ hp
  exact continuousOn_iff_continuous_restrict.mpr (hi.matrix_elem i j)

theorem nablaK_smooth (a b c : X) :
    ContDiffOn ℝ ∞ (fun z => nablaK J₀ G.γ z a b c) C := by
  have hk := G.P.commutator_metric.K_smooth
  have hg := G.P.commutator_metric.Γ_smooth
  have hd := D_smooth (SectionCurl.Commutator.Z a) hk
  exact ((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
    (((hk.clm_apply ((hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).clm_apply
      contDiffOn_const).add ((hk.clm_apply contDiffOn_const).clm_apply
        ((hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const)))

theorem curl_continuous (v : X) : ContinuousOn (G.curlComponent v) C :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (G.inverse_continuous i j).mul (((G.nablaK_smooth (basis i) (basis j) v).sub
      (G.nablaK_smooth v (basis i) (basis j))).continuousOn)

theorem torsion_continuous (i : Fin 2) : ContinuousOn (G.torsionComponent i) C :=
  ((D_smooth (J := J₀) T (one_smooth G.zeta_smooth i)).add
    (G.traceK_smooth.mul (one_smooth G.kappaBar_smooth i))).continuousOn

theorem closed_component (hz : z ∈ C) (i : Fin 2) :
    G.curlComponent (basis i) z = G.torsionComponent i z := by
  let U := Ioo 0 s ×ˢ (univ : Set X)
  have hc : z ∈ closure U := by
    rw [show U = _ from rfl,closure_prod_eq,closure_Ioo G.d.lt.ne,closure_univ]
    exact hz
  have hsub : U ⊆ C := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  apply sub_eq_zero.mp
  apply (((G.curl_continuous (basis i) _ hz).sub (G.torsion_continuous i _ hz)).mono
    hsub).eq_const_of_mem_closure hc
  intro y hy
  obtain ⟨e,he⟩ := G.ortho (hsub hy)
  exact sub_eq_zero.mpr (((G.curl_component (hsub hy) he (basis i)).symm.trans
    (G.codazzi_open hy.1 he (basis i))).trans (G.torsion_component (hsub hy) i))

theorem codazzi_all (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (v : X) : G.curlTrace G.K hz e v = oneFormEquiv X (G.torsionQ z) v := by
  have hb (i : Fin 2) : G.curlTrace G.K hz e (basis i) =
      oneFormEquiv X (G.torsionQ z) (basis i) := by
    rw [G.curl_component hz he,G.closed_component hz,G.torsion_component hz]
  simp only [G.curlTrace_eq hz he,divergence] at hb ⊢
  rw [← basis.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,← mul_sub,hb]

end Curvature.Optical.Hodge.Geometry
