import Curvature.Optical.Bootstrap.GraphPair.Area
import Curvature.Optical.Bootstrap.GraphPair.Pairing.Basic
import Curvature.Analysis.CompactParameter

/-!
# Differentiating a compact test with moving area

Step 3 of `st:fd113-1:graph-pair`. Work on the compact support of
the test, including the time faces. No spatial integrability of
the pointwise time derivative on the whole plane is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def areaTerm (t : Time s) (q : X₂) (φ : V) :=
  ∫ x, areaRate A (t,x) • ⟪Hs.physical zero_le_one φ x,q x⟫_ℂ

theorem pivot_deriv {q : Time s → X₂} {φ : V} {f : X → W₁}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hφ : ⇑(Hs.physical zero_le_one φ) =ᵐ[volume] f)
    {w v : PlaneEvent → W₁}
    (hw : ContinuousOn w (Planar.strip s)) (hv : ContinuousOn v (Planar.strip s))
    (he : ∀ t : Time s, ⇑(q t) =ᵐ[volume] fun x => w (t,x))
    (hd : ∀ t : Time s, ∀ x, HasDerivWithinAt (fun r => w (r,x)) (v (t,x)) (Icc 0 s) t)
    (t : Time s) :
    HasDerivWithinAt (extend fun a => pivot A a (q a) φ)
      ((∫ x, A.setting.J (t,x) • ⟪f x,v (t,x)⟫_ℂ) + areaTerm A t (q t) φ)
      (Icc 0 s) t := by
  let F (a : ℝ) (x : X) := A.setting.J (a,x) • ⟪f x,w (a,x)⟫_ℂ
  let R (a : ℝ) (x : X) := A.setting.J (a,x) • ⟪f x,v (a,x)⟫_ℂ
  let B (a : ℝ) (x : X) := areaRate A (a,x) • ⟪f x,w (a,x)⟫_ℂ
  have hc : ContinuousOn (fun z : PlaneEvent => f z.2) (Planar.strip s) :=
    (hf.continuous.comp continuous_snd).continuousOn
  have hJ := A.setting.J_smooth.continuousOn
  have hs : Icc 0 s ×ˢ tsupport f ⊆ Planar.strip s := prod_mono Subset.rfl (subset_univ _)
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 s ×ˢ tsupport f) :=
    (hJ.smul (hc.inner (𝕜 := ℂ) hw)).mono hs
  have hR : ContinuousOn (Function.uncurry R) (Icc 0 s ×ˢ tsupport f) :=
    (hJ.smul (hc.inner (𝕜 := ℂ) hv)).mono hs
  have hB : ContinuousOn (Function.uncurry B) (Icc 0 s ×ˢ tsupport f) :=
    ((areaRate_continuous A).smul (hc.inner (𝕜 := ℂ) hw)).mono hs
  have hsum : ∀ a ∈ Icc 0 s, ∀ x ∈ tsupport f,
      HasDerivWithinAt (fun r => F r x) (R a x + B a x) (Icc 0 s) a := by
    intro a ha x _
    have hi := (hasDerivWithinAt_const a (Icc 0 s) (f x)).inner ℂ (hd ⟨a,ha⟩ x)
    simpa only [F,R,B,inner_zero_left,add_zero,zero_add,add_comm] using! (J_deriv A ⟨a,ha⟩ x).smul hi
  have h := hasDerivWithinAt_setIntegral_compact (μ := volume)
    (f := F) (g := fun a x => R a x + B a x) (convex_Icc 0 s) hk hF (hR.add hB) hsum t.property
  have hs' (x : X) (hx : x ∈ tsupport f) : (t.val,x) ∈ Icc 0 s ×ˢ tsupport f := ⟨t.property,hx⟩
  have hR' : IntegrableOn (R t) (tsupport f) :=
    (hR.comp (continuous_const.prodMk continuous_id).continuousOn hs').integrableOn_compact hk
  have hB' : IntegrableOn (B t) (tsupport f) :=
    (hB.comp (continuous_const.prodMk continuous_id).continuousOn hs').integrableOn_compact hk
  rw [integral_add hR' hB'] at h
  have heq (a : Time s) : (∫ x in tsupport f, F a x) = pivot A a (q a) φ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [F,image_eq_zero_of_notMem_tsupport hx]),pivot_apply]
    apply integral_congr_ae
    filter_upwards [hφ,he a] with x hx hx'
    rw [hx,hx']
  refine (h.congr_of_mem (fun a ha => (extend_mem _ ⟨a,ha⟩).trans (heq ⟨a,ha⟩).symm)
    t.property).congr_deriv ?_
  congr 1
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [R,image_eq_zero_of_notMem_tsupport hx])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [B,image_eq_zero_of_notMem_tsupport hx]),areaTerm]
  apply integral_congr_ae
  filter_upwards [hφ,he t] with x hx hx'
  rw [hx,hx']

end Curvature.Optical.Bootstrap.GraphPair
