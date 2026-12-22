import Curvature.Initial.BandIsometry.Gram
import Curvature.Initial.ScalarFreeze
import Curvature.Initial.ScalarPackets.Energy

/-!
# High-frequency Gram comparison

For `st:scalar-assembly:band-isometry-prop`, neighboring pieces
share a single chart at the centre of the first piece. The small
cap norm on the second piece is still used at its own centre.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}
variable {D₁ A₁ L₁ C : ℝ}

theorem Partitions.common_cap (P : Partitions) (h : Width) {i j : P.Label h}
    (hne : P.near h L i j) (f : D) :
    AngleSupport (P.piece h j f) (cap i.2.val (P.freezeRadius L * h.val)) := by
  apply (P.piece_cap h j f).mono
  intro w hw
  change dist w i.2.val ≤ _
  have hw' := Metric.mem_closedBall.mp hw
  change dist i.2.val j.2.val ≤ (L:ℝ) * h.val at hne
  refine (dist_triangle_right w i.2.val j.2.val).trans ?_
  unfold freezeRadius
  linarith [mul_nonneg (zero_le_one.trans P.constant) h.property.1.le]

theorem gram_far (h₂ : P2 a plus Symbol.one.bounded P B L A₁)
    (h₃ : P3 a plus Symbol.one.bounded P B L A₁) (hΛ : 1 ≤ Λ) (hf : f ∈ band Λ B)
    (i j : P.Label (width hΛ))
    (hfar : (L:ℝ) * (width hΛ).val < P.separation (width hΛ) i j) :
    ‖gramError a P (width hΛ) f i j‖ ≤ A₁ * K₁ Λ (P.separation (width hΛ) i j) *
      ‖(P.piece (width hΛ) i f).val‖ * ‖(P.piece (width hΛ) j f).val‖ := by
  classical
  by_cases ho : P.opposite i.1 j.1
  · rw [gramError,if_pos ho,norm_zero]
    have hK := Kernel.nonneg hΛ (show 0 ≤ P.separation (width hΛ) i j from dist_nonneg)
    have hA := h₂.nonneg
    positivity
  rw [gramError,if_neg ho,P.piece_orthogonal _ h₂.valid hfar,sub_zero]
  by_cases he : i.1 = j.1
  · exact (h₂.tangent hΛ hf i j he hfar).bound
  exact (h₃.tangent hΛ hf i j he ⟨hfar,ho⟩).bound

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem gram_near (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (hΛ : 1 ≤ Λ) (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B)
    (i j : P.Label (width hΛ)) (hne : P.near (width hΛ) L i j) :
    ‖gramError a P (width hΛ) f i j‖ ≤ nearCost P L Q ε B D₁ *
      ‖(P.piece (width hΛ) i f).val‖ * ‖(P.piece (width hΛ) j f).val‖ := by
  classical
  by_cases ho : P.opposite i.1 j.1
  · rw [gramError,if_pos ho,norm_zero]
    have h := nearCost_nonneg P L Q hc.size.1.le h₁.band_width h₁.nonneg
    positivity
  have hi : P.near (width hΛ) L i i := by
    rw [Partitions.near,Partitions.separation,dist_self]
    exact mul_nonneg (Nat.cast_nonneg _) (width hΛ).property.1.le
  have hw : lpNorm (a.M plus (P.piece (width hΛ) j f)) 2 volume ≤
      D₁ * ‖(P.piece (width hΛ) j f).val‖ := by
    rw [Phase.M,← toReal_eLpNorm (h₁.piece_mem hΛ hf j).1,← Lp.norm_toLp _ (h₁.piece_mem hΛ hf j)]
    exact h₁.piece_norm hΛ hf j
  rw [gramError,if_neg ho]
  refine (hc.freeze_pair a h₁.band_width hΛ hcut (P.piece_band _ hf i) (P.piece_band _ hf j)
    (P.common_cap _ hi f) (P.common_cap _ hne f) h₁.nonneg hw).trans ?_
  unfold nearCost
  rw [mul_assoc (10:ℝ)]
  gcongr
  exact hc.kappa_le

theorem high_isometry (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (h₂ : P2 a plus Symbol.one.bounded P B L A₁) (h₃ : P3 a plus Symbol.one.bounded P B L A₁)
    (h₄ : P4 a P B L₁) (hΛ : 1 ≤ Λ) (hcut : P.cutoff L ≤ Λ) (hf : f ∈ band Λ B) :
    MemLp (a.M plus f) 2 volume ∧
      |lpNorm (a.M plus f) 2 volume ^ 2 - ‖f.val‖ ^ 2| ≤
        bandCost P L Q ε B D₁ A₁ L₁ * ‖f.val‖ ^ 2 := by
  refine ⟨h₁.band_mem hΛ hf,?_⟩
  have hn := nearCost_nonneg P L Q hc.size.1.le h₁.band_width h₁.nonneg
  have hA := h₂.nonneg
  have hk := CK_pos
  have hr := P.rows hΛ h₂.valid hn hA (fun i => ‖(P.piece (width hΛ) i f).val‖)
    (gramError a P (width hΛ) f) (hc.gram_near h₁ hΛ hcut hf) (gram_far h₂ h₃ hΛ hf)
  have he : lpNorm (a.M plus f) 2 volume = ‖h₁.whole hΛ hf‖ := by
    rw [Phase.M,← toReal_eLpNorm (h₁.band_mem hΛ hf).1,← Lp.norm_toLp _ (h₁.band_mem hΛ hf)]
    rfl
  rw [he,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_pow,h₁.gram_split hΛ hf h₂.valid hcut,bandCost,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ (h₄.bound hΛ hf))
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans
    (hr.trans ?_))
  exact mul_le_mul_of_nonneg_left (P.piece_sq_le _ f) (by positivity)

end Comparison
end Curvature.Initial.ScalarAssembly
