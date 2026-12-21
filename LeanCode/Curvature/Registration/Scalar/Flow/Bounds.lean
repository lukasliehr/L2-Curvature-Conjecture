import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Calculus.ForcedGronwall

/-!
# Continuation bounds on one fixed label

For `sc:registration:scalar-existence`, the spatial patch need not be
bounded. The lapse and connection bounds are taken on one compact
time segment for each fixed label. The resulting ball controls every
partial solution with the prescribed terminal data.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

variable {T : ℝ} {D : Set X} {n : Domain → ℝ} {Γ : Domain → Domain →L[ℝ] Domain}
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (h : Coefficients T D n Γ A B)

private theorem terminal_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a b C : ℝ} {w d : ℝ → V} (hC : 0 ≤ C)
    (hc : ContinuousOn d (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt w (d t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, ‖d t‖ ≤ C * ‖w t‖) :
    ∀ t ∈ Icc a b, ‖w t‖ ≤ Real.exp (C*(b-t)) * ‖w b‖ := by
  have hw : ContinuousOn w (Icc a b) := fun _ ht => (hd _ ht).continuousWithinAt
  have hi (s) (hs : s ∈ Icc a b) :
      ‖w s‖ ≤ ‖w b‖ + ∫ r in s..b, (0:ℝ) + C * ‖w r‖ := by
    have hu : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    have hh := (hc.mono hu).intervalIntegrable_of_Icc (μ := volume) hs.2
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (hw.mono hu)
      (fun r hr => (hd r (hu (Ioo_subset_Icc_self hr))).hasDerivAt
        (Icc_mem_nhds (hs.1.trans_lt hr.1) hr.2)) hh
    have hsub := norm_le_norm_sub_add (w s) (w b)
    rw [add_comm,norm_sub_rev,← H] at hsub
    refine hsub.trans (add_le_add le_rfl ?_)
    simp only [zero_add]
    exact (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
      (intervalIntegral.integral_mono_on hs.2 hh.norm
        (((hw.norm.const_mul C).mono hu).intervalIntegrable_of_Icc hs.2) (fun _ hr => hb _ (hu hr)))
  have H := Calculus.forced_gronwall_right hC hw.norm (f := fun _ => 0) (A := ‖w b‖)
    (by simp) (.of_forall fun _ => le_rfl) hi
  simpa only [intervalIntegral.integral_zero,add_zero] using H

namespace Coefficients
include h

theorem rhs_bound {x : X} (hx : x ∈ D) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ s ∈ Icc 0 T, ∀ U : State,
        ‖(rhs n Γ A B (s,x) U).1‖ ≤ C₀ ∧
        ‖(rhs n Γ A B (s,x) U).2‖ ≤ C₁ * ‖U.2‖ := by
  have hm : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) (Icc 0 T ×ˢ D) :=
    fun _ hs => ⟨hs,hx⟩
  have hc : ContinuousOn (fun s : ℝ => (s,x)) (Icc 0 T) := continuous_id.continuousOn.prodMk
    continuousOn_const
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.n_smooth.continuousOn.comp hc hm)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.Γ_smooth.continuousOn.comp hc hm)
  obtain ⟨P,hP⟩ := h.A_bound
  obtain ⟨Q,hQ⟩ := h.B_bound
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hQ₀ : 0 ≤ Q := (norm_nonneg (B 0)).trans (hQ 0)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 (left_mem_Icc.mpr h.time.le))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.mpr h.time.le))
  refine ⟨N*P,K + Q*(N*P),by positivity,by positivity,fun s hs U => ?_⟩
  let v := velocity n A (s,x) U
  have hv : ‖v‖ ≤ N * P := by
    unfold v velocity
    rw [norm_smul]
    exact mul_le_mul (hN s hs) (hP _) (norm_nonneg _) hN₀
  have hv' : ‖B U.1 v‖ ≤ Q * (N*P) :=
    ((B U.1).le_opNorm v).trans (mul_le_mul (hQ _) hv (norm_nonneg _) hQ₀)
  refine ⟨hv,?_⟩
  change ‖U.2.comp (Γ (s,x)) - (B U.1 v).comp U.2‖ ≤ _
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm K]
    exact (U.2.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hK _ hs) (norm_nonneg _))
  · exact ((B U.1 v).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))

theorem continuation (u : X → State) (x : X) (hx : x ∈ D) :
    ∃ C : ℝ, ∀ c ∈ Icc 0 T, ∀ z : ℝ → State, z T = u x →
      (∀ s ∈ Icc c T, HasDerivWithinAt z (field n Γ A B (s,z s,x)) (Icc c T) s) →
      ∀ s ∈ Icc c T, ‖z s‖ ≤ C := by
  obtain ⟨C₀,C₁,h₀,h₁,H⟩ := h.rhs_bound hx
  refine ⟨max (C₀*T + ‖(u x).1‖) (Real.exp (C₁*T)*‖(u x).2‖),fun c hc z hu hd s hs => ?_⟩
  let v := fun r => field n Γ A B (r,z r,x)
  have hc' : ContinuousOn z (Icc c T) := fun _ hr => (hd _ hr).continuousWithinAt
  have hv : ContinuousOn v (Icc c T) := h.field_smooth.continuousOn.comp
    (continuousOn_id.prodMk (hc'.prodMk continuousOn_const))
    (fun _ hr => ⟨Icc_subset_Icc_left hc.1 hr,trivial,hx⟩)
  have hY (r) (hr : r ∈ Icc c T) : HasDerivWithinAt (fun t => (z t).1) (v r).1 (Icc c T) r :=
    (ContinuousLinearMap.fst ℝ Target Lin).hasFDerivAt.comp_hasDerivWithinAt r (hd _ hr)
  have hL (r) (hr : r ∈ Icc c T) : HasDerivWithinAt (fun t => (z t).2) (v r).2 (Icc c T) r :=
    (ContinuousLinearMap.snd ℝ Target Lin).hasFDerivAt.comp_hasDerivWithinAt r (hd _ hr)
  have hB := terminal_gronwall h₁ hv.snd hL
    (fun _ hr => (H _ (Icc_subset_Icc_left hc.1 hr) _).2) s hs
  have hD := (convex_Icc c T).norm_image_sub_le_of_norm_hasDerivWithin_le hY
    (fun _ hr => (H _ (Icc_subset_Icc_left hc.1 hr) _).1) (right_mem_Icc.mpr hc.2) hs
  rw [hu,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub] at hD
  rw [hu] at hB
  have hst := sub_le_self T (hc.1.trans hs.1)
  rw [Prod.norm_def]
  apply max_le_max
  · exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hD.trans (mul_le_mul_of_nonneg_left hst h₀)) le_rfl)
  · exact hB.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst h₁)) (norm_nonneg _))

end Coefficients
end Curvature.Registration.Scalar
