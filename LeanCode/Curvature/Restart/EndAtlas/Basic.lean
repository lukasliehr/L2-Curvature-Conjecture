import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.Introduction.Development.AtlasCut.Chart
import Curvature.Restart.RadialEnd

/-!
# A fixed initial chart and a change of exterior radius

In `st:main:end-atlas` only the initial metric comparison and
the topology of the original chart are used for compactness.
The change of radius may be any one of the diffeomorphisms in
`st:fm205-2:radial-end`. Only its action on the exterior, the
extension, and its identity on the outer tail are needed here.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

/-- Initial end geometry, independent of global Sobolev hypotheses. -/
structure End (D : MaximalData) where
  R : ℝ
  Λ : ℝ
  radius : 1 ≤ R
  Φ : OpenPartialHomeomorph D.M X
  atlas : Φ ∈ maximalAtlas S ∞ D.M
  compact : IsCompact Φ.sourceᶜ
  target : Φ.target = (exterior R : Set X)
  comparison : Green.Comparison D.g Φ Φ.source Λ

def End.ofEndData {D : MaximalData} (A : ClassicalLapse.EndData D) : End D :=
  ⟨A.R,A.Λ,A.radius,A.Φ,A.atlas,A.compact,A.target,A.comparison⟩

theorem End.compact_cap {D : MaximalData} (A : End D) {ℓ : ℝ} (h : A.R < ℓ) :
    IsCompact (Green.endCap A.Φ ℓ) := by
  have hc := A.comparison.bound
  rw [A.Φ.image_source_eq_target] at hc
  exact (Green.compact_caps D.metric A.atlas A.target (zero_lt_one.trans_le A.radius)
    h A.comparison.one (fun y hy v => (hc y hy v).2) le_rfl
    (fun y hy v => (hc y (A.target.symm.le hy) v).1) A.compact D.complete).2.1

structure Change (ℓ : ℝ) where
  chart : OpenPartialHomeomorph X X
  source : chart.source = (exterior ℓ : Set X)
  target : chart.target = (exterior 1 : Set X)
  wide : OpenPartialHomeomorph X X
  wide_source : wide.source = (exterior (ℓ-1/2) : Set X)
  wide_target : wide.target = (exterior (1/2) : Set X)
  smooth : ContDiffOn ℝ ∞ wide wide.source
  inverse : ContDiffOn ℝ ∞ wide.symm wide.target
  agrees : EqOn chart wide chart.source
  fixed : ∀ x : X, ℓ+1 ≤ ‖x‖ → chart x = x

namespace Change
variable {ℓ : ℝ} (Ψ : Change ℓ)

def radial (hℓ : 1 < ℓ) : Change ℓ where
  chart := RadialEnd.exteriorMap hℓ
  source := rfl
  target := RadialEnd.exterior_target hℓ
  wide := RadialEnd.extended hℓ
  wide_source := rfl
  wide_target := RadialEnd.extended_target hℓ
  smooth := (RadialEnd.radial_end hℓ).2.2.2.2.2.2.2.1
  inverse := (RadialEnd.radial_end hℓ).2.2.2.2.2.2.2.2.1
  agrees := fun _ _ => rfl
  fixed _ := RadialEnd.fixed hℓ

theorem sub : Ψ.chart.source ⊆ Ψ.wide.source := by
  rw [Ψ.source,Ψ.wide_source]
  exact fun _ hx => (by linarith : ℓ-1/2 ≤ ℓ).trans_lt hx

theorem sub_target : Ψ.chart.target ⊆ Ψ.wide.target := by
  rw [Ψ.target,Ψ.wide_target]
  exact fun _ hx => (by norm_num : (1/2:ℝ) ≤ 1).trans_lt hx

theorem inverse_agrees : EqOn Ψ.chart.symm Ψ.wide.symm Ψ.chart.target := by
  intro x hx
  have he := Ψ.agrees (Ψ.chart.map_target hx)
  rw [Ψ.chart.right_inv hx] at he
  exact (Ψ.wide.left_inv (Ψ.sub (Ψ.chart.map_target hx))).symm.trans
    (congrArg Ψ.wide.symm he.symm)

theorem inverse_fixed {x : X} (hx : ℓ+1 ≤ ‖x‖) : Ψ.chart.symm x = x := by
  have hm : x ∈ Ψ.chart.source := Ψ.source.symm.le (show ℓ < ‖x‖ by linarith)
  exact (congrArg Ψ.chart.symm (Ψ.fixed x hx)).symm.trans (Ψ.chart.left_inv hm)

theorem chart_smooth : ContDiffOn ℝ ∞ Ψ.chart Ψ.chart.source :=
  (Ψ.smooth.mono Ψ.sub).congr Ψ.agrees

theorem chart_inverse : ContDiffOn ℝ ∞ Ψ.chart.symm Ψ.chart.target :=
  (Ψ.inverse.mono Ψ.sub_target).congr Ψ.inverse_agrees

end Change

namespace End
variable {D : MaximalData} (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))

private theorem maximal {φ : OpenPartialHomeomorph X X}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hi : ContDiffOn ℝ ∞ φ.symm φ.target) :
    A.Φ.trans φ ∈ maximalAtlas S ∞ D.M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_iff_contDiffOn.mpr hφ).comp
      ((contMDiffOn_of_mem_maximalAtlas A.atlas).mono inter_subset_left) (fun _ hx => hx.2),
    (contMDiffOn_symm_of_mem_maximalAtlas A.atlas).comp
      ((contMDiffOn_iff_contDiffOn.mpr hi).mono inter_subset_left) (fun _ hx => hx.2)⟩

private theorem target_comp {φ : OpenPartialHomeomorph X X} {ρ : ℝ}
    (hρ : A.R ≤ ρ) (hs : φ.source = (exterior ρ : Set X)) :
    (A.Φ.trans φ).target = φ.target := by
  rw [OpenPartialHomeomorph.trans_target]
  apply inter_eq_self_of_subset_left
  intro x hx
  exact A.target.symm.le (hρ.trans_lt (hs.le (φ.map_target hx)))

def chart : EndChart D.M where
  core := Green.endCap A.Φ (r+1)
  compact := A.compact_cap (hr.trans (lt_add_one _))
  chart := A.Φ.trans Ψ.chart
  source := by
    rw [OpenPartialHomeomorph.trans_source,Ψ.source,Green.endCap,compl_compl]
    rfl
  target := (A.target_comp (by linarith) Ψ.source).trans Ψ.target
  atlas := A.maximal Ψ.chart_smooth Ψ.chart_inverse

def wideChart := A.Φ.trans Ψ.wide

theorem wide_atlas : A.wideChart Ψ ∈ maximalAtlas S ∞ D.M := A.maximal Ψ.smooth Ψ.inverse

include hr in
theorem wide_target : (A.wideChart Ψ).target = (exterior (1/2) : Set X) :=
  (A.target_comp (by linarith) Ψ.wide_source).trans Ψ.wide_target

theorem chart_inverse {x : X} (hx : x ∈ exterior 1) :
    (A.chart hr Ψ).chart.symm x = (A.wideChart Ψ).symm x :=
  congrArg A.Φ.symm (Ψ.inverse_agrees (Ψ.target.symm.le hx))

theorem fixed {x : X} (hx : x ∈ exterior (r+1+1)) :
    (A.chart hr Ψ).chart.symm x = A.Φ.symm x :=
  congrArg A.Φ.symm (Ψ.inverse_fixed (show r+1+1 < ‖x‖ from hx).le)

end End
end Curvature.Restart.EndAtlas
