import Curvature.Initial.CapSupply.Trace
import Curvature.Initial.RoundCaps

/-!
# Scalar symbols and their angular increments

For `st:initial-dd:near-supply:cap` (2) the background is merely
Borel. Only the remainder is differentiated. The spectral product
with the background remains in the same band and angular cap.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def amplitude (b₀ : Sphere → ℂ) (r : Amplitude) : Amplitude := fun z => b₀ z.2 + r z

def error (ν : Sphere) (r : Amplitude) : Amplitude := fun z => r z - r (z.1,ν)

structure Symbol (b₀ : Sphere → ℂ) (r : Amplitude) (V : ℝ) : Prop where
  nonneg : 0 ≤ V
  background : Measurable b₀
  remainder : Measurable r
  exterior : ∀ x : Space, 3/2 < ‖x‖ → ∀ w, r (x,w) = 0
  regular : ∀ x, ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) 1 (fun w => r (x,w))
  base : ∀ w, ‖b₀ w‖ ≤ V
  value : ∀ z, ‖r z‖ ≤ V
  angular : ∀ x w, ‖RoundCaps.differential (fun z => r (x,z)) w‖ ≤ V

namespace Symbol

variable {b₀ : Sphere → ℂ} {r : Amplitude} {V : ℝ} (H : Symbol b₀ r V)
    {ν : Sphere} {x : Space}

include H

theorem bounded : Bounded (amplitude b₀ r) :=
  ⟨(H.background.comp measurable_snd).add H.remainder,V + V,add_nonneg H.nonneg H.nonneg,
    fun z => (norm_add_le ..).trans (add_le_add (H.base z.2) (H.value z))⟩

theorem frozen_borel (ν : Sphere) : Measurable (fun x => r (x,ν)) :=
  H.remainder.comp (measurable_id.prodMk measurable_const)

theorem error_bounded (ν : Sphere) : Bounded (error ν r) :=
  ⟨H.remainder.sub ((H.frozen_borel ν).comp measurable_fst),
    V+V,add_nonneg H.nonneg H.nonneg,
    fun z => (norm_sub_le ..).trans (add_le_add (H.value z) (H.value (z.1,ν)))⟩

theorem error_le {w : Sphere} {R : ℝ} (hw : w ∈ cap ν R) :
    ‖error ν r (x,w)‖ ≤ (π/2) * R * V :=
  (RoundCaps.increment (H.regular x) (H.angular x) ν w).trans <|
    (mul_le_mul_of_nonneg_left ((RoundCaps.dist_le ν w).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) (by positivity))) H.nonneg).trans_eq
      (mul_comm ..)

theorem error_zero (hx : 3/2 < ‖x‖) (ν w : Sphere) : error ν r (x,w) = 0 := by
  rw [error,H.exterior x hx,H.exterior x hx,sub_self]

theorem background_input {Λ B : ℝ} {f : D} {E : Set Sphere}
    (hf : f ∈ band Λ B) (hs : AngleSupport f E) :
    ∃ g : D, g ∈ band Λ B ∧ AngleSupport g E ∧
      (⇑g.val =ᵐ[volume] fun ξ => b₀ (unit ξ) * f.val ξ) ∧
      ‖g.val‖ₑ ≤ ENNReal.ofReal V * ‖f.val‖ₑ := by
  let F (ξ : Space) := b₀ (unit ξ) * f.val ξ
  have he : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ V * ‖f.val ξ‖ := .of_forall fun ξ => by
    simp only [F,norm_mul]
    exact mul_le_mul_of_nonneg_right (H.base _) (norm_nonneg _)
  have hm : MemLp F 2 volume :=
    MemLp.of_le_mul (Lp.memLp f.val)
      ((H.background.comp Differentiate.unit_measurable).aestronglyMeasurable.mul
        (Lp.memLp f.val).1) he
  have hg := hm.coeFn_toLp
  have hd : hm.toLp F ∈ D := by
    refine ⟨ScalarAssembly.radius f,ScalarAssembly.radius_pos f,?_⟩
    filter_upwards [hg,ScalarAssembly.support f] with ξ h₁ h₂ hξ
    simp only [h₁,F,h₂ hξ,mul_zero]
  let g : D := ⟨hm.toLp F,hd⟩
  have hg' : ⇑g.val =ᵐ[volume] F := hg
  refine ⟨g,?_,?_,hg',?_⟩
  · change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → g.val ξ = 0
    change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → f.val ξ = 0 at hf
    filter_upwards [hg',hf] with ξ h₁ h₂ hξ
    simp only [h₁,F,h₂ hξ,mul_zero]
  · filter_upwards [hg',hs] with ξ h₁ h₂ hξ
    simp only [h₁,F,h₂ hξ,mul_zero]
  · rw [Lp.enorm_def,eLpNorm_congr_ae hg',Lp.enorm_def]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul he _

end Symbol

end Curvature.Initial.CapSupply
