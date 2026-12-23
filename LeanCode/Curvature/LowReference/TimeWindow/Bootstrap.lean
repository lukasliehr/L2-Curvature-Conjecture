import Curvature.LowReference.TimeWindow.Growing
import Curvature.LowReference.TimeWindow.SlabBounds
import Curvature.LowReference.TimeWindow.TrialValues
import Curvature.Strategy.NormalGraph.LabelFields

/-!
# A continuous test for all prefixes

Theorem `st:low-reference:time-window:bootstrap`. On a reference slab with the two regularity fields
and one comparison of its slice charts, all tested quantities are finite. The function `Y` is
continuous and nondecreasing on the closed interval, and `Y(s) ≤ α` holds exactly if all tests hold
on `[0,s]` with the factor `α`. The supremum terms are running norms of continuous paths, the
squares of the integrated terms have bounded densities, and the flux and the scalar quantity are
controlled by the increments at the caps. Only the scalar quantity needs the supremum over `[0,s]`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Coulomb.TimeRecord (SpatialRecord WindowRegularity)
open Extension.Classical (Choices Setup)
open Harmonic (X)
open Strategy (Pair Phases ReferenceLabel ReferenceSlab Slab)
open Strategy.Label

universe u

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

variable {S : Slab.{u}} {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {V : Fin 3 × Pair → S.M → ℝ}

/-- The two forms of `n|k|` agree at every time of the slab. -/
theorem rate_framed {F : ℝ × X → S.M} (Q : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {r : ℝ} (hr : r ∈ Icc 0 S.τ) (x : X) : LeafHessian.rate Q r x =
      LeafHessian.slabRate (Optical.Lapse.Labels.framed Q S.setting).product r x := by
  have hk : ReferenceLapse.NormalEquation.second
      (Optical.Lapse.Labels.framed Q S.setting).product r = Q.second r :=
    funext fun y => Strategy.NormalGraph.second_label S Q (z := (r,y)) ⟨hr,mem_univ y⟩
  refine (dif_pos hr).trans (Eq.trans ?_ (dif_pos hr).symm)
  rw [hk]
  rfl

/-- The distortion `D` is finite, continuous and nondecreasing. -/
theorem distortion_growing (hn : ∀ p, S.n p ≤ 1) (h : SpatialRecord (S.framed Ψ)) :
    Growing S.τ (LeafHessian.distortion (S.coords_product Ψ)) := by
  obtain ⟨C,hC⟩ := h.second_bounded
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC (0,0) ⟨left_mem_Icc.mpr S.positive.le,mem_univ _⟩)
  have hD := Strategy.NormalGraph.distortion_window (S.coords_product Ψ) (a := 0) (b := S.τ) h₀
    le_rfl (by rw [Strategy.NormalGraph.distortion_zero]; exact ENNReal.zero_lt_top)
    fun u hu x => by
      rw [rate_framed _ hu x]
      refine ((S.framed Ψ).slabRate_eq hu x).trans_le ?_
      rw [(S.framed Ψ).K_eq hu x,DivCurl.arrayNorm_eq]
      have h₁ : (S.framed Ψ).n (u,x) ≤ 1 := hn (S.coords Ψ (u,x))
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hC (u,x) ⟨hu,mem_univ _⟩)
  exact .of_real hD.1 hD.2.continuousOn
    ((Strategy.NormalGraph.distortion_mono (S.coords_product Ψ)).monotoneOn _)

variable (hn : ∀ p, S.n p ≤ 1) (h : WindowRegularity S Ψ V) {P : Phases S} {C : ℝ}
    (hC : Terminal.ChartComparison (P.inLabels Ψ) C)

include hn h hC in
/-- The flux and the running scalar quantity are finite, continuous and nondecreasing. -/
theorem caps_growing : Growing S.τ (flux P) ∧ Growing S.τ (scalarSup P) := by
  have hR := curvature_finite h.spatial
  obtain ⟨-,hf,hF,-,-,-,hs,hB⟩ := fixed_caps hn hC (connection_finite h.spatial) hR
  refine ⟨.of_square (L := 2 * C ^ (7/2 : ℝ) * (curvatureSup S 0 S.τ).toReal ^ 2) hf
    fun q s hq hqs hs => ⟨(hF q s hq hqs hs).1,(hF q s hq hqs hs).2.trans ?_⟩,.of_square hs hB⟩
  have hC₀ : 0 ≤ C := zero_le_one.trans hC.one_le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hR.ne (curvatureSup_mono
      (Icc_subset_Icc hq hs))) 2) (by positivity)) (sub_nonneg.mpr hqs)

include h in
/-- The seven instantaneous terms are finite, continuous and nondecreasing. -/
theorem slices_growing : Growing S.τ (runningNorm (S.slice 2 (S.len S.R))) ∧
    Growing S.τ (runningNorm (S.slice 2 (S.len S.A))) ∧
    Growing S.τ (runningNorm (S.slice 2 (S.len (S.full S.A)))) ∧
    Growing S.τ (runningNorm (S.slice 4 (S.len S.A₀))) ∧
    Growing S.τ (runningNorm (S.slice 2 (S.len (S.grad S.A₀)))) ∧
    Growing S.τ (runningNorm (S.slice 3 (S.len (S.grad S.A₀)))) ∧
    Growing S.τ (runningNorm (S.slice (3 / 2) (S.len (S.grad (S.grad S.A₀))))) := by
  obtain ⟨Λ,hΛ,hc⟩ := h.spatial.comparison
  have hg (x v : X) := hc (0,x) ⟨left_mem_Icc.mpr S.positive.le,mem_univ _⟩ v
  have hA₀ := temporal_labels (Ψ := Ψ)
  have key {v : ℝ → ℝ≥0∞} (hv : ContinuousOn v (Icc 0 S.τ) ∧
      ∃ K : ℝ≥0, ∀ u ∈ Icc 0 S.τ, v u ≤ K) : Growing S.τ (runningNorm v) := .running hv.1 hv.2
  exact ⟨key ((curvature_labels (Ψ := Ψ)).path hΛ hg one_le_two h.spatial.curvature),
    key ((spatial_labels (Ψ := Ψ)).path hΛ hg one_le_two h.spatial.connection),
    key (((spatial_labels (Ψ := Ψ)).full S.A_smooth).path hΛ hg one_le_two
      h.spatial.connection_full),
    key (hA₀.path hΛ hg (by norm_num)
      ((Connection.Temporal.interPath_iff (by simp)).mp h.temporal.temporal 4 (by simp))),
    key ((hA₀.grad S.A₀_smooth).path hΛ hg one_le_two
      ((Connection.Temporal.interPath_iff (by simp)).mp h.temporal.gradient 2 (by simp))),
    key ((hA₀.grad S.A₀_smooth).path hΛ hg (by norm_num)
      ((Connection.Temporal.interPath_iff (by simp)).mp h.temporal.gradient 3 (by simp))),
    key (((hA₀.grad S.A₀_smooth).grad (Slab.grad_smooth S.A₀_smooth)).path hΛ hg
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) h.temporal.second)⟩

include hn h hC in
/-- The supremum over `[0,s]` of every tested quantity is finite, continuous and nondecreasing. -/
theorem windowValue_growing {j : Option ReferenceLabel} (hj : j ∈ windowTests) :
    Growing S.τ fun s => ⨆ r ∈ Icc 0 s, windowValue Ψ P j r := by
  obtain ⟨hF,hB⟩ := caps_growing hn h hC
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := slices_growing h
  obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := bulk_terms hn h
  simp only [windowTests,ReferenceLabel.trial,Finset.map_insert,Finset.map_singleton,
    Finset.mem_insert,Finset.mem_singleton,Function.Embedding.some_apply] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (distortion_growing hn h.spatial).sup
  · exact h₁.sup
  · exact hF.sup
  · exact (h₂.add h₃).sup
  · exact (((((h₄.add h₅).add i₁.growing).add h₆).add h₇).add i₂.growing |>.add i₃.growing).sup
  · exact hB
  · exact i₄.growing.sup
  · exact i₅.growing.sup

/-- **Theorem** `st:low-reference:time-window:bootstrap`. All tested quantities and their suprema on
the prefixes are finite. The function `Y` is continuous and nondecreasing on `[0,S]`, and `Y(s) ≤ α`
if and only if `Φ_j(r) ≤ α b_j` for all `j ∈ J` and `0 ≤ r ≤ s`. The equivalence holds for every
real `α`, in particular for `α ≥ 0`. -/
theorem prefix_test {c : Choices} {U : Setup c} {C_I ε M d C : ℝ} (R : ReferenceSlab.{u} U C_I ε)
    (hM : 1 ≤ M) (hd : 0 < d) {V : Fin 3 × Pair → R.S.M → ℝ} (h : WindowRegularity R.S R.label V)
    (hC : Terminal.ChartComparison (R.phases.inLabels R.label) C) :
    (∀ j ∈ windowTests, ∀ s ∈ Icc 0 R.S.τ, windowValue R.label R.phases j s < ⊤ ∧
      ⨆ r ∈ Icc 0 s, windowValue R.label R.phases j r < ⊤) ∧
    ContinuousOn (prefixSize R.label R.phases M ε d) (Icc 0 R.S.τ) ∧
    MonotoneOn (prefixSize R.label R.phases M ε d) (Icc 0 R.S.τ) ∧
    ∀ s ∈ Icc 0 R.S.τ, ∀ α : ℝ, prefixSize R.label R.phases M ε d s ≤ α ↔
      ∀ j ∈ windowTests, ∀ r ∈ Icc 0 s,
        (windowValue R.label R.phases j r).toReal ≤ α * windowBound M ε d j := by
  have hb := windowBound_pos (zero_lt_one.trans_le hM) R.small.size.1 hd
  have hG {j : Option ReferenceLabel} (hj : j ∈ windowTests) :=
    windowValue_growing R.lapse_le h hC hj
  refine ⟨fun j hj s hs => ⟨?_,(hG hj).finite s hs⟩,?_,fun q hq s hs hqs => ?_,fun s hs α => ?_⟩
  · exact (le_iSup₂_of_le s ⟨hs.1,le_rfl⟩ le_rfl).trans_lt ((hG hj).finite s hs)
  · exact ContinuousOn.finset_sup'_apply _ fun j hj => (hG hj).real.div_const _
  · exact Finset.sup'_mono_fun fun j hj => div_le_div_of_nonneg_right
      (ENNReal.toReal_mono ((hG hj).finite s hs).ne ((hG hj).mono hq hs hqs)) (hb j).le
  · rw [prefixSize,Finset.sup'_le_iff]
    refine forall₂_congr fun j hj => ?_
    rw [div_le_iff₀ (hb j)]
    have hf := (hG hj).finite s hs
    refine ⟨fun H r hr => (ENNReal.toReal_mono hf.ne (le_iSup₂_of_le r hr le_rfl)).trans H,
      fun H => ?_⟩
    have h₀ : 0 ≤ α * windowBound M ε d j := ENNReal.toReal_nonneg.trans (H 0 ⟨le_rfl,hs.1⟩)
    refine ENNReal.toReal_le_of_le_ofReal h₀ (iSup₂_le fun r hr => ?_)
    have hr' := (le_iSup₂_of_le (f := fun r (_ : r ∈ Icc 0 s) => windowValue R.label R.phases j r)
      r hr le_rfl).trans_lt hf
    exact (ENNReal.le_ofReal_iff_toReal_le hr'.ne h₀).mpr (H r hr)

end Curvature.LowReference.TimeWindow
