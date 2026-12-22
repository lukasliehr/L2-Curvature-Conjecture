import Curvature.Initial.PacketReflection.Basic

/-!
# Closure of the derivative estimate on the radius domain

Localize by the first n dyadic shells, including the ball meeting
zero. On the output side use Plancherel and lower semicontinuity of
the radial Fourier norm. The first-order characterization recovers
the weak gradient with the same bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open Bounds (D)
open GlobalGram (Operator part part_limit part_ae)
open FIO (Scalar)
open FIO.Coercivity (Radial)
open ScalarSigns (timesRadius timesRadius_ae)
open Sobolev (Hs)
open WordDerivatives (Bound)
open Fourier.Normalization (frequency gradient_norm radial_iff_one)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {A : ℝ} {f g : Scalar}

def energy (f : Scalar) (ξ : Space) := ‖ξ‖ • frequency f ξ

theorem energy_measurable (f : Scalar) : AEStronglyMeasurable (energy f) volume :=
  continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (frequency f))

theorem from_energy (h : eLpNorm (energy f) 2 volume ≤ ENNReal.ofReal A) (ha : 0 ≤ A) :
    Bound f A := by
  have hm : MemLp (energy f) 2 volume := ⟨energy_measurable f,h.trans_lt ENNReal.ofReal_lt_top⟩
  have h₁ := (radial_iff_one f).mp hm
  refine ⟨Lp.memLp f,?_,?_⟩
  · rw [Lp.toLp_coeFn]
    exact h₁
  obtain ⟨v,hv⟩ := h₁
  obtain ⟨G,hG⟩ := Hs.exists_gradient v
  rw [hv] at hG
  refine ⟨G,hG,?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [toReal_eLpNorm hm.1,ENNReal.toReal_ofReal ha] at hh
  exact (gradient_norm hG).trans_le hh

theorem to_energy {v : Space → ℂ} (hv : Bound v A) (he : ⇑f =ᵐ[volume] v) :
    eLpNorm (energy f) 2 volume ≤ ENNReal.ofReal A := by
  obtain ⟨G,hG,h⟩ := hv.class_gradient
  have ht : hv.mem.toLp v = f := Lp.ext (hv.mem.coeFn_toLp.trans he.symm)
  rw [ht] at hG
  rw [gradient_norm hG] at h
  have hm : MemLp (energy f) 2 volume := (radial_iff_one f).mpr (ht ▸ hv.one)
  change lpNorm (energy f) 2 volume ≤ A at h
  have he' := ENNReal.ofReal_le_ofReal h
  rw [← toReal_eLpNorm hm.1,ENNReal.ofReal_toReal hm.2.ne] at he'
  exact he'

theorem part_product (h : Radial f g) (I : Finset ℕ) :
    (timesRadius (part f I)).val = (part g I).val := by
  apply Lp.ext
  filter_upwards [timesRadius_ae (part f I),part_ae f I,part_ae g I,h] with ξ ha hb hc hd
  rw [ha,hc,Bounds.radial,hb]
  by_cases hx : ξ ∈ GlobalGram.union I <;> simp [hx,hd]

theorem closure (T : Operator) (ha : 0 ≤ A)
    (h : ∀ v : D, eLpNorm (energy (T v.val)) 2 volume ≤
      ENNReal.ofReal (A * ‖(timesRadius v).val‖)) (hr : Radial f g) :
    Bound (T f) (A * ‖g‖) := by
  let v (n : ℕ) := part f (Finset.range n)
  have ht : Tendsto (fun n => (v n).val) atTop (𝓝 f) :=
    (part_limit f).comp tendsto_finset_range
  have hu := (frequency.continuous.tendsto (T f)).comp ((T.continuous.tendsto f).comp ht)
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have he : ∀ᵐ ξ ∂volume,
      Tendsto (fun n => energy (T (v (σ n)).val) ξ) atTop (𝓝 (energy (T f) ξ)) :=
    hσ.mono fun ξ hξ => hξ.const_smul ‖ξ‖
  refine from_energy ((Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => energy_measurable (T (v (σ n)).val)) _ he).trans ?_) (by positivity)
  refine liminf_le_of_le ?_ (fun a ha' => ?_)
  · exact ⟨⊥,.of_forall fun _ => bot_le⟩
  obtain ⟨n,hn⟩ := ha'.exists
  refine hn.trans ((h (v (σ n))).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ ha)))
  unfold v
  rw [part_product hr]
  exact GlobalGram.norm_part_le g _

end Curvature.Initial.PacketReflection
