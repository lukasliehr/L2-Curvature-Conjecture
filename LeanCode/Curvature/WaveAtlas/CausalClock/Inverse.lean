import Curvature.Introduction.CauchyRestriction.Clock
import Curvature.Geometry.Temporal.ProperTime.Integral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Inverting an increasing clock on its actual image

For `st:fm203-2:causal-clock` we invert the restricted real function.
The order isomorphism keeps the original parameter subtype, so both
finite and infinite missing ends are covered. The C¹ inverse rule is
proved on closed pieces with their own within-derivatives.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

structure Increasing (D : Time.Domain) (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f D.carrier
  strict : StrictMonoOn f D.carrier

namespace Increasing

variable {D : Time.Domain} {f : ℝ → ℝ} (h : Increasing D f) {a b : ℝ}

def image (h : Increasing D f) : Time.Domain where
  carrier := f '' D.carrier
  connected := (D.connected.isPreconnected.image _ h.continuous).ordConnected
  proper := by
    obtain ⟨x,hx,y,hy,hxy⟩ := D.proper
    exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,h.strict hx hy hxy⟩

def iso (h : Increasing D f) : D ≃o h.image := h.strict.orderIso _ _

def homeo (h : Increasing D f) : D ≃ₜ h.image := by
  letI : OrdConnected D.carrier := D.connected
  letI : OrdConnected h.image.carrier := h.image.connected
  exact h.iso.toHomeomorph

def inverse (_h : Increasing D f) : ℝ → ℝ := Function.invFunOn f D.carrier

theorem iso_val (x : D) : (h.iso x).val = f x.val := rfl
theorem homeo_val (x : D) : (h.homeo x).val = f x.val := rfl

theorem left {x : ℝ} (hx : x ∈ D.carrier) : h.inverse (f x) = x :=
  h.strict.injOn.leftInvOn_invFunOn hx

theorem right {v : ℝ} (hv : v ∈ h.image.carrier) : f (h.inverse v) = v :=
  (Function.invFunOn_pos hv).2

theorem mem {v : ℝ} (hv : v ∈ h.image.carrier) : h.inverse v ∈ D.carrier :=
  (Function.invFunOn_pos hv).1

theorem inverse_val (v : h.image) : (h.iso.symm v).val = h.inverse v.val := by
  obtain ⟨x,rfl⟩ := h.iso.surjective v
  rw [h.iso.symm_apply_apply,h.iso_val,h.left x.property]

theorem inverse_continuous : ContinuousOn h.inverse h.image.carrier := by
  rw [continuousOn_iff_continuous_restrict]
  exact (continuous_subtype_val.comp h.homeo.symm.continuous).congr fun x => h.inverse_val x

theorem inverse_strict : StrictMonoOn h.inverse h.image.carrier := by
  intro u hu v hv huv
  exact (h.strict.lt_iff_lt (h.mem hu) (h.mem hv)).mp (by rwa [h.right hu,h.right hv])

theorem segment (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) :
    MapsTo h.inverse (Icc (f a) (f b)) (Icc a b) := by
  have ha' : f a ∈ h.image.carrier := mem_image_of_mem _ ha
  have hb' : f b ∈ h.image.carrier := mem_image_of_mem _ hb
  intro v hv
  have hs := h.image.connected.out ha' hb' hv
  simpa only [h.left ha,h.left hb] using
    (show h.inverse v ∈ Icc (h.inverse (f a)) (h.inverse (f b)) from
    ⟨h.inverse_strict.monotoneOn ha' hs hv.1,h.inverse_strict.monotoneOn hs hb' hv.2⟩)

theorem inverse_piece (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) :
    ContDiffOn ℝ 1 h.inverse (Icc (f a) (f b)) ∧
      ∀ v ∈ Icc (f a) (f b), 0 < derivWithin h.inverse (Icc (f a) (f b)) v := by
  let A := Icc a b
  let B := Icc (f a) (f b)
  let d := derivWithin f A
  have hm := h.segment ha hb
  have hs : B ⊆ h.image.carrier :=
    h.image.connected.out (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  have hc : ContinuousOn h.inverse B := h.inverse_continuous.mono hs
  have hu : UniqueDiffOn ℝ B := uniqueDiffOn_Icc (h.strict ha hb hab)
  have he (v : ℝ) (hv : v ∈ B) :
      HasDerivWithinAt h.inverse (d (h.inverse v))⁻¹ B v := by
    have hg : f ∘ h.inverse =ᶠ[𝓝[B] v] id :=
      by filter_upwards [self_mem_nhdsWithin] with _ hx using h.right (hs hx)
    have hd : HasDerivWithinAt f (d (h.inverse v)) A (h.inverse v) :=
      (hf.differentiableOn (by simp) _ (hm hv)).hasDerivWithinAt
    have hi := (hc _ hv).tendsto_nhdsWithin hm
    have hinv := hd.hasFDerivWithinAt.of_comp_of_leftInverse hi
      (hasFDerivWithinAt_id _ _) hg
      (f'symm := ContinuousLinearMap.toSpanSingleton ℝ (d (h.inverse v))⁻¹)
      (by intro u; simp [(hp _ (hm hv)).ne',d,A]) hv
    simpa using hinv.hasDerivWithinAt
  have hh (v : ℝ) (hv : v ∈ B) :
      derivWithin h.inverse B v = (d (h.inverse v))⁻¹ := (he v hv).derivWithin (hu _ hv)
  have hd : ContinuousOn d A := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hf).2
  refine ⟨(contDiffOn_one_iff_derivWithin hu).mpr ⟨fun _ hv => (he _ hv).differentiableWithinAt,
    ((hd.comp hc hm).inv₀ (fun _ hv => (hp _ (hm hv)).ne')).congr fun _ hv => hh _ hv⟩,?_⟩
  exact fun v hv => (hh v hv).symm ▸ inv_pos.mpr (hp _ (hm hv))

end Increasing
end Curvature.Causal
