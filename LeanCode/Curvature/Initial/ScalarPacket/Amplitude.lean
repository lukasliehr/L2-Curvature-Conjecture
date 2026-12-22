import Curvature.Initial.ScalarPacket.Gram

/-!
# Splitting the differentiated amplitude

Multiplication by a Cartesian coordinate of the unit frequency is
a contraction on the full ball-supported domain. In a differentiated
word, the remaining product is another one of the fourteen labels.
Both identities hold pointwise in space by absolute integration.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Differentiate (unit unit_measurable normalization)
open ScalarAssembly (radius radius_pos support)
open Bounds (kernel)
variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

theorem coordinate (j : Fin 3) (f : Bounds.D) :
    ∃ h : Bounds.D, ‖h.val‖ₑ ≤ ‖f.val‖ₑ ∧
      ⇑h.val =ᵐ[volume] fun ξ => (unit ξ).val j • f.val ξ := by
  let a := fun ξ => (unit ξ).val j
  have ha : Measurable a := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
    (measurable_subtype_coe.comp unit_measurable)
  have he (ξ : Space) : ‖a ξ • f.val ξ‖ ≤ ‖f.val ξ‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le (unit ξ).val j).trans_eq (norm_eq_of_mem_sphere _))
  have hm : MemLp (fun ξ => a ξ • f.val ξ) 2 volume :=
    (Lp.memLp f.val).mono (ha.aestronglyMeasurable.smul (Lp.memLp f.val).1) (.of_forall he)
  refine ⟨⟨hm.toLp _,radius f,radius_pos f,?_⟩,?_,hm.coeFn_toLp⟩
  · filter_upwards [support f,hm.coeFn_toLp] with ξ hξ hh hx
    rw [hh,hξ hx,smul_zero]
  · change ‖hm.toLp _‖ₑ ≤ _
    rw [Lp.enorm_toLp, Lp.enorm_def]
    exact eLpNorm_mono he

theorem split_kernel (D : Input P ε) {a b c : Inversion.Amplitude}
    (ha : Bounded a) (hb : Bounded b) (hc : Bounded c)
    {f h : Bounds.D} (he : ∀ x, kernel (Inversion.p D.u plus) a f.val x =ᵐ[volume]
      kernel (Inversion.p D.u plus) b h.val x + kernel (Inversion.p D.u plus) c f.val x) :
    D.phase.T plus ha f = D.phase.T plus hb h + D.phase.T plus hc f := by
  funext x
  have hm := (D.phase.signed plus).smooth.continuous.measurable
  change normalization • (∫ ξ, kernel _ a _ x ξ) =
    normalization • (∫ ξ, kernel _ b _ x ξ) + normalization • (∫ ξ, kernel _ c _ x ξ)
  rw [integral_congr_ae (he x),integral_add' (Bounds.section_integrable hm hb h x)
    (Bounds.section_integrable hm hc f x),smul_add]

theorem leading_split (D : Input P ε) (W : Word) (j : Fin 3)
    (ha : Bounded (Differentiate.leading (Inversion.p D.u plus) (amplitude D W) j))
    (hb : Bounded (amplitude D W)) (hc : Bounded (amplitude D (product W j)))
    {f h : Bounds.D} (he : ⇑h.val =ᵐ[volume] fun ξ => (unit ξ).val j • f.val ξ) :
    D.phase.T plus ha f = D.phase.T plus hb h + D.phase.T plus hc f := by
  refine split_kernel D ha hb hc (fun x => ?_)
  filter_upwards [he] with ξ hξ
  by_cases hz : ξ = 0
  · simp [kernel,hz]
  simp only [Pi.add_apply,kernel,if_neg hz,hξ,WordDerivatives.leading_eq,
    product_amplitude,defect_eq,Bounds.r,PiLp.sub_apply,Complex.ofReal_sub,Complex.real_smul,
    smul_eq_mul]
  ring

theorem speed_split (D : Input P ε) (ha : Bounded (amplitude D speed))
    (hb : Bounded (amplitude D one)) (hc : Bounded (amplitude D lapse)) (f : Bounds.D) :
    D.phase.T plus ha f = D.phase.T plus hb f + D.phase.T plus hc f := by
  have hs (z) : amplitude D speed z = amplitude D one z + amplitude D lapse z := by
    change (State.c (D.prepared.state plus z) : ℂ) = ((1:ℝ):ℂ) + ((State.c (D.prepared.state plus z) - 1 : ℝ):ℂ)
    rw [Complex.ofReal_sub,add_sub_cancel]
  refine split_kernel D ha hb hc (fun x => .of_forall fun ξ => ?_)
  by_cases hz : ξ = 0
  · simp [kernel,hz]
  simp only [Pi.add_apply,kernel,if_neg hz,hs,smul_add]

end Curvature.Initial.ScalarPacket
