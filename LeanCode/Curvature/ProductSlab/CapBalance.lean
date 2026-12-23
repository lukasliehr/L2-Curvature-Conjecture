import Curvature.ProductSlab.Energy
import Curvature.ProductSlab.FaceFrame

/-!
# The full strip identity and the face bound

For `st:fd156-1:cap-balance`. The energy balance is only assumed on sublevels of the phases. For a
test the sublevel can be chosen to contain the support on a strip, since a phase has no critical
point on a slice, and hence takes a value above its maximum on the compact support. This gives the
balance of the full strip. The energies at two times differ by at most `∫ |B_f| dV`, and the flux
through every face is at most `2E(s) + 4 ∫ |B_f| dV`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalizedPhase.Interval
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

namespace Framed

variable (D : Framed S) (W : Window S)

/-- The energy of a slice as a real integral. -/
def realEnergy (f : W.J × Space → ℝ) (r : W.J) : ℝ :=
  ∫ x, energyForm (D.setting W) f (r,x) ∂D.μ (D.time W r)

end Framed

namespace Data

variable (D : Data S) (W : Window S) {f : W.J × Space → ℝ}

/-- Every slice contains a point where the phase exceeds a given value of the slice. -/
theorem exists_above (σ : Sign) (θ : Sphere) (r : W.J) (x : Space) :
    ∃ y, D.w W σ θ (r,x) < D.w W σ θ (r,y) := by
  by_contra! hn
  have hs : SmoothScalar A (D.w W σ θ) := D.w_smooth σ θ W
  have hm : IsLocalMax (fun y => D.w W σ θ (r,y)) x := .of_forall hn
  have hz : (D.setting W).d (D.w W σ θ) (r,x) = 0 := by
    funext i
    rw [D.d_slice W hs,hm.fderiv_eq_zero]
    rfl
  have hp := (D.phase W σ θ).slope_pos (r,x)
  rw [← (D.phase W σ θ).oriented_slope (r,x),slope_frame (D.setting W),hz] at hp
  simp [arraySq] at hp

variable (hb : D.Balance W) (hf : Test A f)
include hb hf

/-- The energy balance of the full strip between two times of the cut. -/
theorem strip_balance {u v : W.J} (huv : u.val < v.val) : D.realEnergy W f v +
    ∫ q in {q : W.J × Space | q.1.val ∈ Icc u.val v.val}, workForm (D.setting W) f q ∂D.vol W =
      D.realEnergy W f u := by
  set s : Set (W.J × Space) := {q | q.1.val ∈ Icc u.val v.val} with hs
  have hsm : MeasurableSet s := time_measurable W.J measurableSet_Icc
  have hu : u.val ∈ Icc u.val v.val := left_mem_Icc.mpr huv.le
  have hv : v.val ∈ Icc u.val v.val := right_mem_Icc.mpr huv.le
  rcases (differentialSupport A f ∩ s).eq_empty_or_nonempty with he | hne
  · have hz (q : W.J × Space) (hq : q ∈ s) : q ∉ differentialSupport A f := fun h =>
      (he ▸ ⟨h,hq⟩ : q ∈ (∅ : Set (W.J × Space)))
    have h₁ : D.realEnergy W f v = 0 := integral_eq_zero_of_ae
      (.of_forall fun x => energyForm_zero _ (hz (v,x) hv))
    have h₂ : D.realEnergy W f u = 0 := integral_eq_zero_of_ae
      (.of_forall fun x => energyForm_zero _ (hz (u,x) hu))
    rw [h₁,h₂,setIntegral_eq_zero_of_forall_eq_zero fun q hq => workForm_zero _ (hz q hq),add_zero]
  · let σ : Sign := ⟨1,Or.inr rfl⟩
    let θ : Sphere := ⟨EuclideanSpace.single 0 1,by simp⟩
    have hc : Continuous fun q : W.J × Space => q.1.val :=
      continuous_subtype_val.comp continuous_fst
    have hK : IsCompact (differentialSupport A f ∩ s) :=
      hf.compact.inter_right (isClosed_Icc.preimage hc)
    obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hne (D.w_continuous σ θ W).continuousOn
    obtain ⟨y,hy⟩ := D.exists_above W σ θ p.1 p.2
    let H : Face D W := ⟨σ,θ,D.w W σ θ (p.1,y),u.val,v.val,huv,
      Icc_subset_Icc u.property.1 v.property.2,⟨(p.1,y),rfl,hp.2⟩⟩
    have hz (q : W.J × Space) (hq : q ∈ s) (hw : H.c ≤ D.w W σ θ q) :
        q ∉ differentialSupport A f := fun h =>
      absurd (hw.trans (hmax ⟨h,hq⟩)) (not_le.mpr hy)
    have hflux : H.flux f = 0 := by
      have h₀ : ∫⁻ q, ENNReal.ofReal (H.ray f q ^ 2 + H.screen f q ^ 2) ∂H.measure = 0 := by
        rw [← lintegral_zero (μ := H.measure)]
        refine lintegral_congr_ae ?_
        filter_upwards [H.measure_mem] with q hq
        have hd := Atoms.derivative_zero (hz q hq.2 hq.1.ge)
        rw [H.ray_zero hd,H.screen_zero hd]
        simp
      rw [Face.flux,h₀,mul_zero]
    have hcap (r : W.J) (hr : r.val ∈ Icc u.val v.val) :
        D.cap W H.region f r = D.realEnergy W f r := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans
        (integral_congr_ae (.of_forall fun x => stress_form _ _ _))
      rw [stress_form]
      refine energyForm_zero _ (hz (r,x) hr ?_)
      by_contra! hn
      exact hx ⟨hn.le,hr⟩
    have hsrc : D.source W H.region f = ∫ q in s, workForm (D.setting W) f q ∂D.vol W := by
      have h₁ : ∫ q in s, workForm (D.setting W) f q ∂D.vol W =
          ∫ q in H.region, workForm (D.setting W) f q ∂D.vol W := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hsm
          (fun q (hq : q ∈ H.region) => hq.2) fun q hq => workForm_zero _ (hz q hq.1 ?_)
        by_contra! hn
        exact hq.2 ⟨hn.le,hq.1⟩
      rw [h₁]
      exact integral_congr_ae (.of_forall fun q => bulk_eq _ _ _)
    have h := hb H f hf
    rw [hflux,hsrc] at h
    have hl : D.cap W H.region f H.last = D.realEnergy W f v := hcap v hv
    have hi : D.cap W H.region f H.first = D.realEnergy W f u := hcap u hu
    rw [hl,hi,EReal.coe_ennreal_zero,add_zero,EReal.coe_eq_coe_iff] at h
    linarith

end Data
end Curvature.ProductSlab
