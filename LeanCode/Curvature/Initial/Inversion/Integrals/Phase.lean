import Curvature.Initial.Inversion.Metric.Basic
import Curvature.Optical.NormalData.Symbol

/-!
# Signed spatial derivatives and amplitudes

Definition `st:initial-inversion:setting` (2). The sign acts on the
angle and the phase, leaving the flat formula unchanged. Strict
positivity uses the metric at the spatial point, with no global
upper or lower ellipticity constant.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Inversion
set_option maxHeartbeats 450000
open Parabolic.Graph (Field)
open Angular (Sphere)
open RicciCoordinates (form coord form_apply)
open Optical (Dx)
open Optical.NormalData (signed column column_norm column_apply)
open Sobolev (axis)

local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2))

def p (u : Seed) (σ : Sign) := signed u σ

def q (u : Seed) (σ : Sign) (z : X × Sphere) := column (Dx (p u σ) z.2 z.1)

def square (g : Field) (u : Seed) (σ : Sign) (z : X × Sphere) :=
  form (G g z.1) (q u σ z) (q u σ z)

def c (g : Field) (u : Seed) (σ : Sign) (z : X × Sphere) := √(square g u σ z)

def flat : Seed := fun z => ⟪z.1,z.2.val⟫

theorem q_entry (u : Seed) (σ : Sign) (z : X × Sphere) (i : Fin 3) :
    q u σ z i = Dx (p u σ) z.2 z.1 (axis i) := by
  rw [← column_apply]
  simp [q,axis,EuclideanSpace.inner_single_right]

theorem square_eq (g : Field) (u : Seed) (σ : Sign) (z : X × Sphere) :
    square g u σ z = ∑ i, ∑ j, G g z.1 i j * (q u σ z i * q u σ z j) :=
  form_apply ..

theorem flat_smooth_phase : ContMDiff A 𝓘(ℝ,ℝ) ∞ flat := by
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,X) ∞ (fun w : Sphere => w.val) :=
    contMDiff_coe_sphere
  have hi : ContDiff ℝ ∞ (fun y : X × X => ⟪y.1,y.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hi.contMDiff.comp (contMDiff_fst.prodMk_space (hc.comp contMDiff_snd))

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Data g gbar u R₀)

include D

theorem p_smooth (σ : Sign) : ContMDiff A 𝓘(ℝ,ℝ) ∞ (p u σ) := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus]
    exact D.smooth
  rw [p,Optical.NormalData.signed_minus]
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : Sphere => -w) := contMDiff_neg_sphere
  exact (D.smooth.comp (contMDiff_fst.prodMk (hn.comp contMDiff_snd))).neg

theorem p_exterior (σ : Sign) {x : X} (hx : R₀ ≤ ‖x‖) (w : Sphere) :
    p u σ (x,w) = ⟪x,w.val⟫ := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus,D.exterior x hx]
  rw [p,Optical.NormalData.signed_minus]
  change -u (x,-w) = _
  rw [D.exterior x hx]
  change -⟪x,-w.val⟫ = _
  rw [inner_neg_right,neg_neg]

theorem p_regular (σ : Sign) (x : X) (w : Sphere) : Dx (p u σ) w x ≠ 0 := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus]
    exact D.regular x w
  rw [p,Optical.NormalData.signed_minus]
  change fderiv ℝ (fun y => -u (y,-w)) x ≠ 0
  rw [fderiv_fun_neg,neg_ne_zero]
  exact D.regular x (-w)

theorem q_smooth (σ : Sign) : ContMDiff A 𝓘(ℝ,X) ∞ (q u σ) := by
  have hd := Optical.PreparedInitial.spatial (p_smooth D σ)
  have hc : ContDiff ℝ ∞ column := (InnerProductSpace.toDual ℝ X).symm.contDiff
  exact hc.contMDiff.comp hd

theorem q_ne (σ : Sign) (z : X × Sphere) : q u σ z ≠ 0 :=
  norm_ne_zero_iff.mp ((column_norm _).trans_ne (norm_ne_zero_iff.mpr (p_regular D σ _ _)))

variable {F : Field} (hF : Metric F)

include hF

theorem square_pos (σ : Sign) (z : X × Sphere) : 0 < square F u σ z :=
  Parabolic.Graph.form_positive (hF.inverse.positive _) (q_ne D σ z)

theorem c_pos (σ : Sign) (z : X × Sphere) : 0 < c F u σ z :=
  Real.sqrt_pos.mpr (square_pos D hF _ _)

theorem square_smooth (σ : Sign) : ContMDiff A 𝓘(ℝ,ℝ) ∞ (square F u σ) := by
  have hc : ContDiff ℝ ∞ (RicciCoordinates.field (G F)) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular hF.inverse.smooth.contDiffOn)
  intro z
  have ha := hc.contDiffAt (x := z.1) |>.contMDiffAt
  have he := q_smooth D σ z
  exact ((ha.comp z contMDiffAt_fst).clm_apply he).clm_apply he

theorem c_smooth (σ : Sign) : ContMDiff A 𝓘(ℝ,ℝ) ∞ (c F u σ) := by
  intro z
  exact (Real.contDiffAt_sqrt (square_pos D hF σ z).ne').contMDiffAt.comp z
    (square_smooth D hF σ z)

theorem amplitude_smooth (σ : Sign) :
    ContMDiff A 𝓘(ℝ,ℂ) ∞ (fun z => (c F u σ z : ℂ)) :=
  Complex.ofRealCLM.contDiff.contMDiff.comp (c_smooth D hF σ)

end Curvature.Initial.Inversion
