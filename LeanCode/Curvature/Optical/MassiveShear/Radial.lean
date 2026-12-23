import Curvature.Optical.MassiveShear.ScreenCurvature
import Curvature.Optical.MassiveShear.Transfer

/-!
# The commutator with the optical normal derivative

For `st:a19-massive-shear:commutators` with `Z = bN`, `K_Z = bΘ` and `r_Z = (b/2)(β+β̲)`. The
projected bracket identity is `𝐃_a Z - C_Z a = K_Z(a)♯`, since the normal part of `𝐃_a Z` cancels
against the torsion. In a vacuum the screen curvature along `Z` is the skew array of `r_Z`, so the
commutator is `-K_Z` in the derivative slot and `-J_{Z,a}` in every tensor slot.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

namespace AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}

/-- The projected bracket identity in a chart. -/
theorem radial_shift (hq : q ∈ P.R) {a : V} (ha : P.proj q a = a) :
    P.cov (fun w => P.b w • P.N w) q a - (P.jet q).nor (P.b q • P.N q) a =
      P.b q • (P.jet q).sharp ((P.jet q).theta a) := by
  have hL := laws hq
  have hb : P.D P.b q a = P.b q * (P.jet q).db a := by
    have h := Patch.D_log (P := P.toPatch) smooth_b hq (b_pos hq).ne'
    have h' : (P.jet q).db a = (P.b q)⁻¹ * P.D P.b q a :=
      congrArg (fun A : V →L[ℝ] ℝ => A a) h
    rw [h',mul_inv_cancel_left₀ (b_pos hq).ne']
  have hN := hL.DN_screen a
  rw [show (P.jet q).proj a = a from ha,jet_DN hq] at hN
  have hz : (P.jet q).zeta a = (P.jet q).kappa a + (P.jet q).db a := by
    rw [Jet.zeta_apply,show (P.jet q).proj a = a from ha]
  have hc := LocalMetric.cov_smul (P := P.toLocalMetric) smooth_b smooth_N hq a
  have hn : (P.jet q).nor (P.N q) a =
      -(P.jet q).kappa a • (P.jet q).T - ((P.jet q).kappa a - (P.jet q).zeta a) • P.N q :=
    hL.nor_N a
  change P.toLocalMetric.cov (fun w => P.b w • P.N w) q a - _ = _
  rw [hc,show P.toLocalMetric.D P.b q a = _ from hb,Jet.nor_smul]
  change _ + P.b q • P.cov P.N q a - P.b q • (P.jet q).nor (P.N q) a = _
  rw [hN,hn,hz]
  module

end AngularGeometry.LocalOptics

namespace MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)
open Function (update)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {r : ℕ}

/-- The field `Z = bN`. -/
def radial (θ : A) (p : ℝ × M) : ℝ × E := P.b p θ • P.N p θ

/-- The second form `K_Z = bΘ`. -/
def KZ (p : ℝ × M) (θ : A) : Form (ℝ × E) := P.b p θ • (P.jet p θ).theta

/-- The curvature `r_Z = (b/2)(β+β̲)`. -/
def rZ (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ := (P.b p θ / 2) • (P.beta p θ + betaBar P p θ)

/-- The normal part `C_X = (1-Π)𝐃_X` on the screen. -/
def normalMap (p : ℝ × M) (θ : A) (X : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) := (P.jet p θ).nor X

/-- The skew endomorphism `J_{Z,a}` of the screen, extended by projection. -/
def JZ (p : ℝ × M) (θ : A) (a : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (P.jet p θ).skew (rZ P p θ) (radial P θ p) (P.proj p θ a)

theorem rZ_apply (X : ℝ × E) :
    rZ P p θ X = P.b p θ / 2 * (P.beta p θ X + betaBar P p θ X) := rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] {P}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

theorem comp_radial {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O) : P.Vector hψ θ (radial P θ)
      (fun _ hχ q => (P.optics hχ hψ).b q • (P.optics hχ hψ).N q) where
  smooth _ _ := LocalOptics.smooth_b.smul LocalOptics.smooth_N
  value χ hχ p hp hx := by
    rw [radial,map_smul,(comp_N hψ hθ).value χ hχ p hp hx,(comp_b hψ hθ).value χ hχ p hp hx]

section Point

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem rZ_proj (X : ℝ × E) : rZ P p θ (P.proj p θ X) = rZ P p θ X := by
  have h := (P.laws hp hθ).proj_proj X
  have h₁ : P.beta p θ (P.proj p θ X) = P.beta p θ X := by
    rw [P.beta_apply,P.beta_apply,show P.proj p θ (P.proj p θ X) = P.proj p θ X from h]
  have h₂ : betaBar P p θ (P.proj p θ X) = betaBar P p θ X := by
    rw [betaBar_apply,betaBar_apply,show P.proj p θ (P.proj p θ X) = P.proj p θ X from h]
  rw [rZ_apply,rZ_apply,h₁,h₂]

/-- The normal maps are the normal parts of the derivatives of screen vector fields. -/
theorem normalMap_eq {Y : ℝ × M → A → ℝ × E} (hY : P.JointVector Y)
    (hs : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ ∈ O, P.proj p θ (Y p θ) = Y p θ) (X : ℝ × E) :
    normalMap P p θ X (Y p θ) =
      D.cov p (fun p => Y p θ) X - P.proj p θ (D.cov p (fun p => Y p θ) X) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have h := hY.comp hψ (preferred_angle hθ)
  have hq := mem_point (P := P) hp hθ
  have hc := LocalOptics.cov_normal (P := P.optical p θ) (h.smooth _ (preferred_atlas p))
    (fun w hw => by
      obtain ⟨p',θ',hp',hx,hθ',rfl⟩ := P.of_chart hw
      have h' := (hY.comp hψ hθ')
      have hv := h'.value _ (preferred_atlas p) p' hp' hx
      have hv' := (h'.proj hθ').value _ (preferred_atlas p) p' hp' hx
      rw [hs p' hp' θ' hθ'.2,hv] at hv'
      exact hv'.symm) hq X
  rw [normalMap,jet_at (P := P) hp hθ,h.cov_at hp hθ,proj_at (P := P) hp hθ,h.at hp]
  exact eq_sub_of_add_eq' hc.symm

/-- `C_a = -k_P(a,·)T - Θ(a,·)N` for a screen vector. -/
theorem normalMap_screen {a : ℝ × E} (ha : P.proj p θ a = a) (Y : ℝ × E) :
    normalMap P p θ a Y = -(P.jet p θ).eta a Y • D.T p - (P.jet p θ).theta a Y • P.N p θ := by
  have h := (P.laws hp hθ).nor_screen a Y
  rwa [show (P.jet p θ).proj a = a from ha] at h

/-- `C_Z = -bκT - b(κ-ζ)N`. -/
theorem normalMap_radial (Y : ℝ × E) : normalMap P p θ (radial P θ p) Y =
    -(P.b p θ * (P.jet p θ).kappa Y) • D.T p -
      (P.b p θ * ((P.jet p θ).kappa Y - (P.jet p θ).zeta Y)) • P.N p θ := by
  rw [normalMap,radial,Jet.nor_smul]
  change P.b p θ • (P.jet p θ).nor (P.jet p θ).N Y = _
  rw [(P.laws hp hθ).nor_N]
  change P.b p θ • (-(P.jet p θ).kappa Y • D.T p -
    ((P.jet p θ).kappa Y - (P.jet p θ).zeta Y) • P.N p θ) = _
  module

/-- `C_Z = (b/2)[(-κ̄-(κ+d_P log n-ζ))L - ζB]`. -/
theorem normalMap_null (Y : ℝ × E) : normalMap P p θ (radial P θ p) Y =
    (P.b p θ / 2) • ((-(P.jet p θ).U Y - ((P.jet p θ).kappa Y + (P.jet p θ).v Y -
      (P.jet p θ).zeta Y)) • P.L p θ - (P.jet p θ).zeta Y • P.B p θ) := by
  rw [normalMap,radial,Jet.nor_smul]
  change P.b p θ • (P.jet p θ).nor (P.jet p θ).N Y = _
  rw [(P.laws hp hθ).nor_N_null]
  change P.b p θ • (1/2 : ℝ) • ((-(P.jet p θ).U Y - ((P.jet p θ).kappa Y + (P.jet p θ).v Y -
      (P.jet p θ).zeta Y)) • P.L p θ - (P.jet p θ).zeta Y • P.B p θ) = _
  module

/-- The Lorentz adjoint of `C_X`. -/
theorem normalMap_adjoint (X Y H : ℝ × E) :
    D.metric p Y ((P.jet p θ).adj X H) = D.metric p (normalMap P p θ X Y) H :=
  (P.laws hp hθ).adjoint X Y H

/-- The entries of `J_{Z,a}` on the screen. -/
theorem JZ_entries {a X Y : ℝ × E} (ha : P.proj p θ a = a) (hX : P.proj p θ X = X)
    (hY : P.proj p θ Y = Y) : D.metric p X (JZ P p θ a Y) =
      rZ P p θ Y * D.metric p X a - rZ P p θ X * D.metric p a Y +
        (D.metric p (normalMap P p θ (radial P θ p) X) (normalMap P p θ a Y) -
          D.metric p (normalMap P p θ a X) (normalMap P p θ (radial P θ p) Y)) := by
  have h := (P.laws hp hθ).pair_skew (rZ P p θ) (radial P θ p) a X Y
  rw [show (P.jet p θ).proj a = a from ha,show (P.jet p θ).proj X = X from hX,
    show (P.jet p θ).proj Y = Y from hY] at h
  rw [JZ,ha]
  exact h

theorem JZ_skew (a X Y : ℝ × E) :
    D.metric p X (JZ P p θ a Y) = -D.metric p (JZ P p θ a X) Y :=
  (P.laws hp hθ).skew_symm (rZ P p θ) (radial P θ p) (P.proj p θ a) X Y

theorem JZ_mem (a Y : ℝ × E) : P.proj p θ (JZ P p θ a Y) = JZ P p θ a Y :=
  (P.laws hp hθ).proj_skew _ _ _ _

theorem JZ_congr {a a' Y Y' : ℝ × E} (ha : P.proj p θ a = P.proj p θ a')
    (hY : P.proj p θ Y = P.proj p θ Y') : JZ P p θ a Y = JZ P p θ a' Y' :=
  (P.laws hp hθ).skew_congr (rZ P p θ) (radial P θ p) ha hY

/-- The projected bracket identity `𝐃_a Z - C_Z a = K_Z(a)♯`. -/
theorem radial_shift {a : ℝ × E} (ha : P.proj p θ a = a) :
    D.cov p (radial P θ) a - normalMap P p θ (radial P θ p) a = D.sharp p (KZ P p θ a) := by
  have h := comp_radial (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)
  have ha' := ha
  rw [proj_at (P := P) hp hθ] at ha'
  have hc := LocalOptics.radial_shift (mem_point (P := P) hp hθ) ha'
  have hs : D.sharp p (KZ P p θ a) = P.b p θ • (P.jet p θ).sharp ((P.jet p θ).theta a) :=
    map_smul (D.metric p).inverse (P.b p θ) ((P.jet p θ).theta a)
  rw [hs,h.cov_at hp hθ,normalMap,h.at hp,jet_at (P := P) hp hθ,b_at (P := P) hp hθ]
  exact hc

/-- The screen curvature along `Z` in a vacuum. -/
theorem curvature_radial (hv : D.Vacuum) {a Y : ℝ × E} (ha : P.proj p θ a = a)
    (hY : P.proj p θ Y = Y) : P.proj p θ (D.Rop p (radial P θ p) a Y) =
      rZ P p θ Y • a - D.metric p a Y • D.sharp p (rZ P p θ) := by
  have hL := P.laws hp hθ
  refine hL.ext fun W => ?_
  have hW : P.proj p θ (P.proj p θ W) = P.proj p θ W := hL.proj_proj W
  have h₁ : D.metric p (P.proj p θ (D.Rop p (radial P θ p) a Y)) W =
      P.b p θ * D.four p (P.N p θ) a (P.proj p θ W) Y := by
    refine (proj_pair hp hθ _ W).trans ?_
    rw [radial,map_smul,smul_apply,smul_apply,map_smul]
    rfl
  have h₂ : D.metric p (D.sharp p (rZ P p θ)) W = rZ P p θ W := hL.sharp_pair _ W
  have h₃ : D.metric p (P.proj p θ W) a = D.metric p a W := by
    refine (proj_pair hp hθ W a).trans ?_
    rw [ha]
    exact hL.symm W a
  have hr := rZ_proj (P := P) hp hθ W
  rw [rZ_apply] at hr
  refine h₁.trans ?_
  change _ = D.metric p (rZ P p θ Y • a - D.metric p a Y • D.sharp p (rZ P p θ)) W
  rw [curvature_N hp hθ ha hW hY hv,h₃,map_sub,map_smul,map_smul,sub_apply,smul_apply,smul_apply,
    h₂,smul_eq_mul,smul_eq_mul,← hr,rZ_apply]
  ring

end Point
end MassiveShear
end Curvature.Optical
