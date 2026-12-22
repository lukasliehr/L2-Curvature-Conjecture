import Curvature.Optical.Bootstrap.Degenerate.Positive.Fields

/-!
# Degenerate optical prefixes of positive duration

Lemma `st:fd112-2:zero`, positive duration. The hypotheses are given
on every level of the same straightening. Thus vanishing expansion
on each level implies vanishing on the entire ambient slab. This
also gives the incoming derivative, including on the two caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Degenerate

open Sharp (X Cutoff slab)
open Sharp.Frame (SlabField Smooth)
open Heat (Profiles)
open Planar (strip)
open Angular (Space)

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    (A : Selection C p K₀ h η s)

local notation "W" => ClosedData.cylinder 0 s Space
local notation "ξ" => OpenPartialHomeomorph.refl Space

theorem ambient_tau_zero (h0 : ∀ z, A.B.Bounds z p h 0) :
    EqOn (A.B.d.tauIn ξ) 0 W := by
  rintro ⟨t,x⟩ hx
  obtain ⟨⟨z,y⟩,he⟩ := (A.B.slice_bijective hx.1).2 x
  let R : Selection C p K₀ h η s := { A with z := z }
  have hy : (t,y) ∈ strip s := ClosedData.mem hx.1
  have hh : R.setting.τ (t,y) = 0 := tau_zero R (h0 z) hy
  have hξ : ξ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas (0:Space)
  rw [R.setting.tau_lift hy,R.setting.d.tau_coordinates hξ (R.setting.mem hy)
    (mem_univ _)] at hh
  change A.B.d.tauIn ξ (t,A.B.x (t,z,y)) = 0 at hh
  change A.B.x (t,z,y) = x at he
  rw [he] at hh
  exact hh

theorem ambient_derivative_zero (h0 : ∀ z, A.B.Bounds z p h 0) {x : Event} (hx : x ∈ W) :
    fderivWithin ℝ (A.B.d.tauIn ξ) W x = 0 := by
  have he : EqOn (A.B.d.tauIn ξ) (fun _ => 0) W := ambient_tau_zero A h0
  rw [fderivWithin_congr he (he hx),fderivWithin_const_apply]

theorem mass_zero (h0 : ∀ z, A.B.Bounds z p h 0) : EqOn (A.B.mass A.z) 0 (strip s) := by
  intro q hq
  change fderivWithin ℝ (A.B.d.tauIn ξ) W (A.setting.Φ q) (A.B.d.B (A.setting.Φ q)) -
    A.B.d.nu (A.setting.Φ q) * A.setting.τ q = 0
  rw [ambient_derivative_zero A h0 (A.setting.mem hq).1,zero_apply,tau_zero A (h0 A.z) hq,
    Pi.zero_apply,mul_zero,sub_zero]

theorem vanish (h0 : ∀ z, A.B.Bounds z p h 0) :
    EqOn A.setting.χ 0 (strip s) ∧ EqOn A.setting.zeta 0 (strip s) ∧
    EqOn A.setting.kappaBar 0 (strip s) ∧ EqOn A.setting.defect 0 (strip s) ∧
    EqOn A.setting.τ 0 (strip s) ∧ EqOn A.setting.w 0 (strip s) ∧
    EqOn (A.B.mass A.z) 0 (strip s) :=
  ⟨chi_zero A (h0 _),zeta_zero A (h0 _),kappaBar_zero A (h0 _),defect_zero A (h0 _),
    tau_zero A (h0 _),w_zero A (h0 _),mass_zero A h0⟩

end Curvature.Optical.Bootstrap.Degenerate
