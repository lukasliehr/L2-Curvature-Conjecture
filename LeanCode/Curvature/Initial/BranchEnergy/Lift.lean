import Curvature.Initial.BranchEnergy.Estimate
import Curvature.Initial.MeasurableScale
import Curvature.Heat.PlaneScalar.Tests

/-!
# Lifting a real H³ path

A real H³ path gives a complex H³ path without any change of
norm. The graph application can in particular use the integer
paths furnished by `st:fm061-1:measurable-scale`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Sobolev (Hs Complexified)
open Parabolic.Graph (Plane)
open Heat.PlaneScalar (identify)
open ForcedStrip.Norms (Horizontal)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

def scalar : Complexified ℝ →L[ℂ] ℂ :=
  identify.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem scalar_embed (a : ℝ) : scalar (Complexified.embed a) = (a:ℂ) := by
  apply identify.injective
  change identify (identify.symm _) = _
  rw [identify.apply_symm_apply]
  change _ = Complexified.ofPair a 0
  simp [Complexified.ofPair]

def includeReal (b : ℝ) : Hs.realSpace b 2 ℝ →L[ℝ] Horizontal b :=
  ((Hs.store b 2 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (((scalar.compLpL 2 volume).restrictScalars ℝ).comp
      (((Hs.store b 2 (Complexified ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
        (Hs.realSpace b 2 ℝ).subtypeL))

theorem stored {b : ℝ} (u : Hs.realSpace b 2 ℝ) :
    ⇑(includeReal b u).stored =ᵐ[volume] fun ξ => scalar (u.val.stored ξ) :=
  scalar.coeFn_compLpL u.val.stored

theorem includeReal_norm {b : ℝ} (u : Hs.realSpace b 2 ℝ) : ‖includeReal b u‖ = ‖u‖ := by
  change ‖(includeReal b u).stored‖ = ‖u.val.stored‖
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [stored u] with ξ he
  rw [he]
  exact identify.symm.norm_map _

theorem includeReal_rep (u : Hs.realSpace 3 2 ℝ) (y : Plane) :
    (includeReal 3 u).representative y = ((Hs.realRepresentative u y : ℝ) : ℂ) := by
  have hb : ((2 : ℕ) : ℝ) / 2 < 3 := by norm_num
  have he : Complexified.embed (Hs.realRepresentative u y) = u.val.representative y :=
    congrFun (Hs.embed_realRepresentative hb u) y
  rw [← scalar_embed,he,Hs.representative_integral,Hs.representative_integral,
    ← scalar.integral_comp_comm (Sobolev.integrable_kernel_smul (Hs.frequency_integrable hb u.val)
      (2*π) y)]
  refine integral_congr_ae ?_
  filter_upwards [stored u] with ξ h
  simp only [Hs.frequency,h,map_smul,← Complex.coe_smul]

variable {r : ℝ} {p : Scalar}

theorem Regular.of_real (hr : -2 < r) (hs : Smooth r p)
    (u : ℝ → Hs.realSpace 3 2 ℝ) (hu : ContDiffOn ℝ 1 u (I r))
    (hv : ∀ t ∈ I r, ⇑(Hs.realPhysical (by norm_num : (0:ℝ) ≤ 3) (u t)) =ᵐ[volume] p t) :
    Regular r p := by
  let V := Path.ofC1 hr (includeReal 3 ∘ u) ((includeReal 3).contDiff.comp_contDiffOn hu)
  refine ⟨V,Lift.of_physical hs (fun t ht => ?_)⟩
  have hb : ((2 : ℕ) : ℝ) / 2 < 3 := by norm_num
  refine (Hs.representative_ae hb (includeReal 3 (u t)) _).symm.trans ?_
  filter_upwards [Hs.realRepresentative_ae hb (u t) (by norm_num),hv t ht] with y hy hy'
  rw [includeReal_rep,hy,hy']
  rfl

theorem Regular.of_decay (h : MeasurableScale.Data r (Function.uncurry p)) :
    Regular r p := by
  obtain ⟨v,hv⟩ := h.real [] 3
  exact of_real h.lower (fun _ ht => h.slice_smooth [] ht) v
    (hv.smooth.of_le (by simp)) hv.values

end Curvature.Initial.BranchEnergy
