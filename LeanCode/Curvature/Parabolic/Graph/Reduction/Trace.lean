import Curvature.Parabolic.Graph.Reduction.Basic
import Curvature.Parabolic.Coefficients.Bounds

/-!
# Smooth translated traces with the original slope bound

Use the common zero-order realization to compare any pair of
integer orders. Translation in the horizontal plane then gives
smoothness into order six even for the joint parameter and shift.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction
open Sobolev (Domain Hs axis)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem slope_value (v : H 6) (y : Plane) :
    Coefficients.slope (rep (Coefficients.Q (Coefficients.trace5 v)) y) =
      initialSlope v y := by
  apply PiLp.ext
  intro i
  have he := (jetOf_value (by norm_num : (1:ℝ) < 4)
    (by norm_num : (4:ℝ)+1 ≤ 5) (Coefficients.trace5 v) y).2 i
  rw [Coefficients.trace5,realLower_value (by norm_num)] at he
  exact he

theorem slope_translate (v : H 6) (h y : Plane) :
    initialSlope (realTranslate 6 h ℝ v) y = initialSlope v (y+h) := by
  have hu : rep (realTranslate 6 h ℝ v) = fun x => rep v (x+h) :=
    funext (Translation.value (by norm_num) h v)
  have hc : ContDiff ℝ 1 (rep v) :=
    Hs.realRepresentative_contDiff (k := 1) (by norm_num) v
  have hd := (hc.differentiable one_ne_zero (y+h)).hasFDerivAt
  apply PiLp.ext
  intro i
  unfold initialSlope
  rw [hu]
  exact DFunLike.congr_fun
    (hd.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const h)).fderiv (axis i)

namespace Family
variable {d : ℕ} (F : Family d)

theorem compatible {j m : ℕ} (hjm : j ≤ m) {l : Domain d} (hl : l ∈ F.Λ) :
    realLower (Nat.cast_le.mpr hjm) 2 ℝ (F.v m l) = F.v j l := by
  apply realLower_injective (Nat.cast_nonneg j)
  rw [realLower_trans,F.common m l hl,F.common j l hl]

theorem trace_smooth : ContDiffOn ℝ ∞ F.trace F.P := by
  have hs := Translation.smooth F.isOpen 6 (by decide) F.v (fun j _ => F.smooth j)
    (fun _ hm _ hl => F.compatible hm hl)
  refine (orderSix.contDiff.comp_contDiffOn (hs.mono (show F.P ⊆ F.Λ ×ˢ univ
    from fun _ hp => ⟨hp.1,trivial⟩))).congr ?_
  intro p _
  exact (Translation.lower_comm (by norm_num : (6:ℝ) ≤ ((6:ℕ):ℝ)) p.2
    (F.v 6 p.1)).symm

theorem trace_value (p : Domain d × Plane) (y : Plane) :
    rep (F.trace p) y = rep (F.v 6 p.1) (y+p.2) := by
  rw [trace,Translation.value (by norm_num),orderSix,realLower_value (by norm_num)]

theorem trace_zero (l : Domain d) : F.trace (l,0) = orderSix (F.v 6 l) := by
  apply Translation.ext (by norm_num)
  intro x
  change rep (realTranslate 6 0 ℝ (orderSix (F.v 6 l))) x = _
  rw [Translation.value (by norm_num),add_zero]
  rfl

theorem trace_norm {p : Domain d × Plane} (hp : p ∈ F.P) : ‖F.trace p‖ ≤ F.K := by
  rw [trace,realTranslate_norm]
  exact (realLower_norm _ _).trans (F.norm_le _ hp.1)

theorem trace_slope {p : Domain d × Plane} (hp : p ∈ F.P) (y : Plane) :
    ‖Coefficients.slope (rep (Coefficients.Q (Coefficients.trace5 (F.trace p))) y)‖ ≤ η := by
  rw [slope_value,trace,slope_translate]
  exact F.slope_le _ hp.1 _

end Family
end Curvature.Parabolic.Graph.Reduction
