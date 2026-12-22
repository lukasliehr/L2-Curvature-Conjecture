import Curvature.Initial.ScalarSigns
import Curvature.Initial.PacketReflection.Extension

/-!
# Real-linear isometries of the scalar output

Postcompose each spatial weak gradient component with the same
isometry. Thus a signed conjugation preserves the full square sum,
with no additional numerical factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (D Bounded)
open ScalarAssembly (extended)
open ScalarSigns (timesRadius reflect)
open Optical.NormalData (plus minus)
open Sobolev (Gradient HasWeakGradient)
open WordDerivatives (Bound)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε A : ℝ} {d : Input P ε}

theorem post {f : Space → ℂ} (h : Bound f A) (L : ℂ →L[ℝ] ℂ)
    (hl : ∀ z, ‖L z‖ = ‖z‖) : Bound (L ∘ f) A := by
  obtain ⟨G,hG,hg⟩ := h.gradient
  let V : Space → Gradient 3 ℂ := fun x => WithLp.toLp 2 fun i => L (G x i)
  have he (x : Space) : ‖V x‖ = ‖G x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Sobolev.gradient_norm_sq,V,hl]
  have hv : MemLp V 2 volume := by
    refine (Lp.memLp G).mono ?_ (.of_forall fun x => (he x).le)
    exact ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ fun i => L.continuous.measurable.comp
        ((PiLp.continuous_apply 2 _ i).measurable.comp
          (Lp.stronglyMeasurable G).measurable))).aestronglyMeasurable
  have hm : MemLp (L ∘ f) 2 volume :=
    h.mem.mono (L.continuous.comp_aestronglyMeasurable h.mem.1)
      (.of_forall fun x => (hl _).le)
  refine ⟨hm,?_,hv.toLp _,⟨(hm.locallyIntegrable (by norm_num)).locallyIntegrableOn _,?_⟩,?_⟩
  · rw [← Fourier.Normalization.radial_iff_one,Fourier.Normalization.radial_iff_partials]
    intro i
    have hi : MemLp (fun x => V x i) 2 volume := (memLp_piLp_iff.mp hv) i
    exact ⟨hi.toLp _,((hG.2 i).postcomp L).congr (ae_restrict_of_ae hm.coeFn_toLp.symm)
      (ae_restrict_of_ae hi.coeFn_toLp.symm)⟩
  · intro i
    refine ((hG.2 i).postcomp L).congr EventuallyEq.rfl (ae_restrict_of_ae ?_)
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
    rfl
  · rw [Lp.norm_toLp,eLpNorm_congr_norm_ae (.of_forall he),← Lp.enorm_def,toReal_enorm]
    exact hg

theorem minus_core {a b : Inversion.Amplitude} {ha : Bounded a} {hb : Bounded b}
    {c : ℂ} (hc : ‖c‖ = 1) (he : ∀ x w, conj (a (x,-w)) = c * b (x,w))
    (h : Core d plus hb A) : Core d minus ha A := by
  intro f
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.mul ℝ ℂ c)
  have hl (z : ℂ) : ‖L z‖ = ‖z‖ := by
    change ‖conj (c*z)‖ = _
    rw [Complex.norm_conj,norm_mul,hc,one_mul]
  have ht : d.phase.T minus ha f = L ∘ d.phase.T plus hb (reflect f) := by
    funext x
    change _ = conj (c * d.phase.T plus hb (reflect f) x)
    rw [← ScalarSigns.operator d.phase ha hb he,starRingEnd_self_apply]
  obtain ⟨h₁,h₂⟩ := h (reflect f)
  rw [ScalarSigns.weighted_norm_eq] at h₂
  rw [ht]
  refine ⟨?_,post h₂ L hl⟩
  rw [← ofReal_norm,ScalarSigns.norm_reflect,ofReal_norm] at h₁
  exact (eLpNorm_congr_norm_ae (.of_forall fun _ => hl _)).trans_le h₁

end Curvature.Initial.PacketReflection
