import Curvature.Registration.Global.Coarse.Charts

/-!
# The local distance estimate in one retained graph

For `st:global-maximal:coarse`, the past graph of radius RU
contains the smaller closed ball of radius Rm. A path short enough
to enter the local comparison cannot exit that ball. Transport the
two labels forward separately, then use a single terminal segment.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ : ℝ} (W : StripWindow K v₀)

namespace StripWindow

theorem connected (s : W.J) : ConnectedSpace (W.Original s) :=
  (W.dev.slice s).surjective.connectedSpace (W.dev.slice s).continuous

def dist (s : W.J) :=
  letI := W.connected s
  (W.dev.space.slab.slice_metric s).dist

theorem ofReal_dist (s : W.J) (x y : W.Original s) :
    ENNReal.ofReal (W.dist s x y) = (W.dev.space.slab.slice_metric s).edist x y :=
  letI := W.connected s
  (W.dev.space.slab.slice_metric s).ofReal_dist x y

theorem gap : 0 < W.b.val - W.a.val := sub_pos.mpr W.lt

end StripWindow

namespace FamilyGeometry
variable {W} {F : FamilyConstants} {R : UnitSlab true} {ψ : StripCap W R}
    (G : FamilyGeometry W F R ψ)

theorem graph_short {p q : W.Original W.a} {x : X} (hx : ‖x‖ < F.R₁)
    (hp : G.pa x = p) (h : W.dist W.a p q ≤ F.step W.r) :
    ∃ y : X, ‖y‖ < F.Rm ∧ G.pa y = q ∧
      ‖y-x‖ ≤ (W.r/√F.Λ)⁻¹ * (W.dist W.a p q + (W.b.val-W.a.val)) := by
  let g := W.dev.space.slab.slice_metric W.a
  let χ := G.readA
  have ha := F.step_pos W.scale
  have hb : 0 < W.r / √F.Λ := div_pos W.scale (Real.sqrt_pos.mpr F.Λ_pos)
  have he : x ∈ χ.target :=
    mem_ball_zero_iff.mpr (hx.trans F.middle)
  have hm : p ∈ χ.source := hp ▸ χ.map_target he
  have hr : χ p = x := (congrArg χ hp.symm).trans (χ.right_inv he)
  let δ := min (F.step W.r) (W.b.val-W.a.val)
  have hδ : 0 < δ := lt_min ha W.gap
  have hn : 0 ≤ W.dist W.a p q := ENNReal.toReal_nonneg
  have hh : g.edist p q < ENNReal.ofReal (W.dist W.a p q + δ) := by
    rw [← W.ofReal_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn]
    exact lt_add_of_pos_right _ hδ
  obtain ⟨P,hP⟩ := g.exists_admissible_lt hh
  have hl := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (g.length_nonneg P)).mp hP
  have ht : closedBall (0:X) F.Rm ⊆ χ.target := closedBall_subset_ball F.Rm_bounds.2
  obtain ⟨h₁,h₂⟩ := g.exit_length G.readA_atlas hb ht G.graph_lower hm
    (by rw [hr]; exact hx.trans F.Rm_bounds.1) P
  have hsub : MapsTo P.curve (Icc 0 1) (χ.source ∩ χ ⁻¹' ball 0 F.Rm) := by
    by_contra hn
    have H := h₁ hn
    rw [hr] at H
    have hδ' : δ ≤ F.step W.r := min_le_left _ _
    have hs := F.twice_step W.r
    linarith only [h,hl,hδ',H,hs,mul_le_mul_of_nonneg_left hx.le hb.le]
  have hq := hsub (right_mem_Icc.mpr zero_le_one)
  rw [P.finish] at hq
  refine ⟨χ q,mem_ball_zero_iff.mp hq.2,χ.left_inv hq.1,?_⟩
  have hh' := h₂ hsub
  rw [hr] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (hl.le.trans (add_le_add_right
    (show δ ≤ W.b.val-W.a.val from min_le_right _ _) _)) (inv_nonneg.mpr hb.le))

private theorem two_displacements {x y x' y' : X} {d : ℝ}
    (hx : ‖x'-x‖ ≤ F.C₀ * W.d) (hy : ‖y'-y‖ ≤ F.C₀ * W.d)
    (hxy : ‖y-x‖ ≤ (W.r/√F.Λ)⁻¹ * (d + (W.b.val-W.a.val))) (hd : 0 ≤ d) :
    W.r * √F.Λ * ‖y'-x'‖ ≤ F.C₂ * (d + (W.b.val-W.a.val)) := by
  have hr := W.scale
  have hl := Real.sqrt_pos.mpr F.Λ_pos
  have h₀ := F.C₀_pos
  have hh : ‖y'-x'‖ ≤ 2 * (F.C₀ * W.d) + (W.r/√F.Λ)⁻¹ * (d + (W.b.val-W.a.val)) := by
    have ht := norm_sub_le_norm_sub_add_norm_sub y' y x'
    have ht' := norm_sub_le_norm_sub_add_norm_sub y x x'
    rw [norm_sub_rev x x'] at ht'
    linarith
  refine (mul_le_mul_of_nonneg_left hh (mul_pos hr hl).le).trans ?_
  have he : W.r * √F.Λ * (W.r / √F.Λ)⁻¹ = F.Λ := by
    rw [inv_div]
    field_simp
    exact Real.sq_sqrt F.Λ_pos.le
  rw [mul_add,← mul_assoc _ ((W.r/√F.Λ)⁻¹),he,StripWindow.d,FamilyConstants.C₂]
  have H := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl.le) h₀.le) hd
  field_simp
  nlinarith only [H]

theorem local_coarse (p q : W.Original W.a)
    (hp : W.transport W.a W.b p ∈ G.inner) (h : W.dist W.a p q ≤ F.step W.r) :
    W.dist W.b (W.transport W.a W.b p) (W.transport W.a W.b q) ≤
      F.C₂ * (W.dist W.a p q + (W.b.val-W.a.val)) := by
  obtain ⟨x,hx,hp'⟩ := G.transport (show p ∈ W.transport W.a W.b ⁻¹' G.inner from hp)
  have hx' := mem_ball_zero_iff.mp hx
  obtain ⟨y,hy,hq,hl⟩ := G.graph_short hx' hp' h
  obtain ⟨x',hx₁,he₁,hb₁⟩ := G.transported (hx'.trans (F.middle.trans F.outer))
  obtain ⟨y',hy₁,he₂,hb₂⟩ := G.transported (hy.trans (F.Rm_bounds.2.trans F.outer))
  rw [hp'] at he₁
  rw [hq] at he₂
  rw [he₁,he₂]
  have hu := G.terminal_segment hx₁ hy₁
  rw [← W.ofReal_dist] at hu
  have H := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg W.scale.le (Real.sqrt_nonneg _)) (norm_nonneg _))).mp hu
  exact H.trans (two_displacements (W := W) (F := F) hb₁ hb₂ hl ENNReal.toReal_nonneg)

end FamilyGeometry
end Curvature.Registration
