import Curvature.Graph.AEAtlas.Basic
import Curvature.WaveAtlas.Cover.Original
import Curvature.Harmonic.LimitNotation.Charts

/-!
# Affine triples in the full wave atlas

For `st:fd030-3:ae-atlas`, enlarge each normalized unit ball to a
triple while retaining a chart defined on an open neighborhood of
its closure. The old coordinates and their scale are part of the
witness.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X)
open WaveAtlas (Layout)
open Weighted.Elliptic (CoreAtlas)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r H : ℝ} {N : ℕ}


open Harmonic.LimitNotation (rescaledChart rescaledChart_apply rescaledChart_source
  rescaledChart_target rescaledChart_atlas)

structure Auxiliary (E : Layout Y r H N) where
  e : OpenPartialHomeomorph Y X
  patch : Patch E e
  extension : ∃ c ∈ maximalAtlas S ∞ Y, closure e.source ⊆ c.source ∧
    closedBall 0 3 ⊆ c.target ∧ EqOn c e e.source

namespace Auxiliary

variable {E : Layout Y r H N}

def small (a : Auxiliary E) := a.e.source ∩ a.e ⁻¹' ball (0:X) 1

theorem small_open (a : Auxiliary E) : IsOpen a.small :=
  a.e.continuousOn.isOpen_inter_preimage a.e.open_source isOpen_ball

private def centered (e : OpenPartialHomeomorph Y X) (p : Y) :=
  e.trans (Homeomorph.subRight (e p)).toOpenPartialHomeomorph

variable [IsManifold S ∞ Y]

private theorem centered_atlas {e : OpenPartialHomeomorph Y X}
    (he : e ∈ maximalAtlas S ∞ Y) (p : Y) : centered e p ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · exact ((contMDiffOn_of_mem_maximalAtlas he).mono (fun _ hx => hx.1)).sub_const (e p)
  · have hs : ContMDiff S S ∞ (fun x : X => x + e p) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp hs.contMDiffOn (fun _ hx => hx.2)

variable [T2Space Y]

theorem covered (E : Layout Y r H N) (p : Y) : ∃ a : Auxiliary E, p ∈ a.small := by
  obtain ⟨i,hi⟩ := E.U_cover p
  let c := centered (E.θ i) p
  have hp : p ∈ c.source := ⟨hi.1,mem_univ _⟩
  have he : c p = 0 := sub_self _
  have ht : (0:X) ∈ c.target := he ▸ c.map_source hp
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds ht)
  let s := ε/3
  have hs : 0 < s := by unfold s; positivity
  let d := rescaledChart c hs
  have hd : d ∈ maximalAtlas S ∞ Y := rescaledChart_atlas hs (centered_atlas (E.θ_atlas i) p)
  have dp : p ∈ d.source := (rescaledChart_source hs c).symm ▸ hp
  have dz : d p = 0 := by rw [show d = _ from rfl,rescaledChart_apply,he,smul_zero]
  have hD : closedBall (0:X) 3 ⊆ d.target := by
    rw [show d = _ from rfl,rescaledChart_target]
    intro x hx
    apply hb
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
    have hn := mem_closedBall_zero_iff.mp hx
    exact (mul_le_mul_of_nonneg_left hn hs.le).trans_eq (by unfold s; ring)
  let e := (d.symm.restrOpen (ball (0:X) 3) isOpen_ball).symm
  have hde : e ∈ maximalAtlas S ∞ Y := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hd).mono (fun _ hx => hx.1),
      (contMDiffOn_symm_of_mem_maximalAtlas hd).mono (fun _ hx => hx.1)⟩
  have hclosure : closure e.source ⊆ d.source := by
    have hc := (WaveAtlas.Layout.compact_ball (c := d) hD).isClosed
    have hsub : e.source ⊆ d.source ∩ d ⁻¹' closedBall (0:X) 3 :=
      fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2⟩
    exact (closure_minimal hsub hc).trans inter_subset_left
  have hsub : e.source ⊆ (E.θ i).source := fun _ hx => hx.1.1.1
  have ha (x : Y) (_ : x ∈ e.source) : E.θ i x = E.θ i p + s • e x := by
    change E.θ i x = E.θ i p + s • (s⁻¹ • (E.θ i x - E.θ i p))
    rw [smul_inv_smul₀ hs.ne',add_sub_cancel]
  let P : Patch E e := ⟨i,E.θ i p,s,hs,hde,
    inter_eq_right.mpr (ball_subset_closedBall.trans hD),hsub,ha⟩
  refine ⟨⟨e,P,d,hd,hclosure,hD,fun _ _ => rfl⟩,⟨dp,?_⟩,?_⟩
  · change d p ∈ ball (0:X) 3
    rw [dz]
    exact mem_ball_self (by norm_num)
  · change d p ∈ ball (0:X) 1
    rw [dz]
    exact mem_ball_self (by norm_num)

end Auxiliary
end Curvature.Graph.AEAtlas
