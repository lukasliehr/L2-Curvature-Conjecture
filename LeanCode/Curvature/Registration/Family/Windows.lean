import Curvature.Registration.Family
import Curvature.Registration.Family.Cover
import Curvature.Registration.Family.Cylinder

/-!
# Registered families on physical windows

Theorem 125.13 (`st:a2-registered-family:windows`). All the radii
are chosen before either input. A window may have an arbitrary
physical spacetime, independent of the reference carriers and their
source labels. No finiteness at higher orders is used.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Extension.Classical (Choices Setup)

universe u v w z a b
variable {c : Choices} (s : Setup c) {cStar Cext M η K v₀ : ℝ}

set_option linter.checkUnivs false in
/-- The whole radius function is retained, in particular when fixing
a single signed input for use on many physical prefixes. -/
structure Witness (cStar Cext M : ℝ) where
  η₀ : ℝ
  threshold : η₀ ∈ Ioc (0:ℝ) 1
  c : ℝ
  positive : 0 < c
  F : FamilyConstants
  R₀ : ℝ
  θ : ℝ
  outer : F.R₂ < R₀
  margin : 0 < θ
  r₁ : ∀ {K v₀ e : ℝ}, 0 ≤ K → 0 < v₀ → e ∈ Ioc (0:ℝ) η₀ → ℝ
  radius : ∀ {K v₀ e : ℝ} (hK : 0 ≤ K) (hv : 0 < v₀) (he : e ∈ Ioc (0:ℝ) η₀),
    r₁ hK hv he ∈ Ioc (0:ℝ) 1 ∧ r₁ hK hv he ≤ physicalRadius K hv e
  families : ∀ {K v₀ e : ℝ} (hK : 0 ≤ K) (hv : 0 < v₀) (he : e ∈ Ioc (0:ℝ) η₀)
    (W : StripWindow.{u,v,w,z} K v₀) (A : SignedReference.{a,b} s cStar Cext M e),
    W.r ≤ r₁ hK hv he → W.b.val-W.a.val ≤ c*W.r →
    ∃ Q : Set (W.Original W.b), Nonempty (Registered W F A Q)

variable (hc : 0 < cStar) (hC : 1 ≤ Cext) (hM : 1 ≤ M)

include hc hC hM in
theorem windows : Nonempty (Witness.{u,v,w,z,a,b} s cStar Cext M) := by
  let p : FamilyParameters := ⟨M,hM⟩
  have H (K v₀ e : ℝ) (hK : 0 ≤ K) (hv : 0 < v₀) (he : e ∈ Ioc (0:ℝ) p.threshold) :=
    radii.{u,v,w,z} s hc hC hK hv (η := e) ⟨he.1,he.2.trans p.threshold_mem.2⟩
  refine ⟨⟨p.threshold,p.threshold_mem,p.c,p.c_pos,p.constants,p.R₀,p.θ,
    p.radii.2.2.2.2.2.1,p.radii.2.2.2.2.2.2,
    fun {_ _ _} hk hv he => (H _ _ _ hk hv he).choose,?_,?_⟩⟩
  · intro K v e hk hv he
    exact ⟨(H K v e hk hv he).choose_spec.1,(H K v e hk hv he).choose_spec.2.1⟩
  · intro K v e hk hv he W A hr hl
    have hh := (H K v e hk hv he).choose_spec.2
    have hd : W.d ≤ p.c := (div_le_iff₀ W.scale).mpr hl
    obtain ⟨Q,I,ho,_⟩ := cover (p := p) (W := W) A he.2 hd (hr.trans hh.1) (hh.2 W hr)
    refine ⟨Q,⟨I,ho,?_⟩⟩
    intro i
    exact comparison (I i).cap.B (I i).G (I i).size hM
      (p.family_comparison (TerminalCover.N p)).1
      (show M ≤ 6*M from by linarith)

end Curvature.Registration.Family
