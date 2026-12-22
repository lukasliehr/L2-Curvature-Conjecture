import Curvature.Initial.Antipodal.Gap
import Curvature.Initial.Antipodal.Patches

/-!
# One high shell against a separated lower ball

Only the high input is split. The lower ball includes the origin.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open Bounds (D)

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {ha : A1 u R₀}
    {U H ε Λ : ℝ} (P : Partitions)

def lower {Λ : ℝ} (hΛ : 0 < Λ) : Window where
  E := closedBall (0:Space) (Λ/2)
  measurable := measurableSet_closedBall
  R := Λ/2
  positive := by positivity
  bound := fun _ h => mem_closedBall_zero_iff.mp h

theorem lower_piece (hU : 0 ≤ U) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hc : ∀ f : D, Control a ha U H ε f) (hΛ : 1 ≤ Λ) {v w : D}
    (hv : ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0)
    (hw : BallSupport w (Λ/2)) (s : Fin P.N) :
    ‖pair (a.M plus (P.coarse s v)) (a.M plus w)‖ ≤
      18 * U * H * ε * ‖v.val‖ * ‖w.val‖ := by
  have hl : 0 < Λ := by linarith
  have hr : 0 < 2*Λ := by positivity
  have hd : 0 < 3*Λ/16 := by positivity
  have hk : 0 < Λ/4 := by positivity
  let W := patch P s Λ hr
  let e := (P.center s).val
  have he : ‖e‖ = 1 := norm_eq_of_mem_sphere (P.center s)
  have est (V : Window) : Estimate a ha U H ε V :=
    ⟨hU,mul_nonneg hH hε,fun _ => hc _⟩
  have hp : ∀ ξ ∈ W.E, 3*Λ/16 ≤ ⟪e,ξ⟫_ℝ - 3*Λ/4 := by
    intro ξ hξ
    have hn : Λ ≤ ‖ξ‖ := hξ.1.1
    have h₀ : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
    have h₁ := (abs_le.mp (angular_change P he (s := s) hξ.2)).1
    have h₂ : (15:ℝ)/16 ≤ ⟪e,(Differentiate.unit ξ).val⟫_ℝ := by
      change -(1/16:ℝ) ≤ ⟪e,(Differentiate.unit ξ).val⟫_ℝ - ⟪e,e⟫_ℝ at h₁
      linarith
    rw [projection]
    linarith [mul_le_mul hn h₂ (by norm_num) (norm_nonneg _)]
  have hq : ∀ ξ ∈ (lower hl).E, Λ/4 ≤ 3*Λ/4 - ⟪e,ξ⟫_ℝ := by
    intro ξ hξ
    have h₁ := (abs_le.mp (abs_real_inner_le_norm e ξ)).2
    rw [he,one_mul] at h₁
    linarith [show ‖ξ‖ ≤ Λ/2 from (lower hl).bound ξ hξ]
  have hw' : w.val ∈ (lower hl).X := by
    change ∀ᵐ ξ ∂volume, ξ ∉ (lower hl).E → w.val ξ = 0
    filter_upwards [hw] with ξ hx hn
    exact hx (lt_of_not_ge fun h => hn (mem_closedBall_zero_iff.mpr h))
  refine ((est W).gap (est (lower hl)) he (3*Λ/4) hd hk hp hq
    (v := P.coarse s v) (w := w) (patch_mem P s hr hv) hw').trans ?_
  change 3 * (2 * Λ + Λ/2) * U * H * ε * _ * _ / _ ≤ _
  calc
    _ = (120/7:ℝ) * U * H * ε * ‖(P.coarse s v).val‖ * ‖w.val‖ := by field_simp; ring
    _ ≤ _ := by
      gcongr
      · norm_num
      exact coarse_norm _ _ _

theorem pair_coarse (v w : D)
    (hv : ∀ s, MemLp (a.M plus (P.coarse s v)) 2 volume)
    (hw : MemLp (a.M plus w) 2 volume) :
    pair (a.M plus v) (a.M plus w) =
      ∑ s, pair (a.M plus (P.coarse s v)) (a.M plus w) := by
  have hm : ∑ s, a.M plus (P.coarse s v) = a.M plus v := by
    rw [← map_sum]
    exact congrArg (a.M plus) (P.alpha.sum_cut v)
  rw [← hm]
  simp only [pair,Finset.sum_apply,inner_sum]
  apply integral_finsetSum
  intro s _
  apply (L2.integrable_inner (hw.toLp _) ((hv s).toLp _)).congr
  filter_upwards [hw.coeFn_toLp,(hv s).coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem separated (hU : 0 ≤ U) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hc : ∀ f : D, Control a ha U H ε f) (hΛ : 1 ≤ Λ) {v w : D}
    (hv : ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0) (hw : BallSupport w (Λ/2)) :
    ‖pair (a.M plus v) (a.M plus w)‖ ≤
      18 * P.N * U * H * ε * ‖v.val‖ * ‖w.val‖ := by
  rw [pair_coarse P v w (fun s => (hc _).mem) (hc w).mem]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => lower_piece P hU hH hε hc hΛ hv hw s)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Curvature.Initial.Antipodal
