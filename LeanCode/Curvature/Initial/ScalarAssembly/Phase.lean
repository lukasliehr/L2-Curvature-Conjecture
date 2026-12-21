import Curvature.Initial.Bounds.Signed
import Curvature.Initial.CapArea
import Curvature.FIO.Coupled.Fourier

/-!
# Scalar assembly phase and optional comparisons

Definition 63.3, `st:scalar-assembly:setting` (N1),(N2). Flatness
of the metric is unconditional. The affine exterior of the phase,
the quantitative bound and the chart comparison are independent
predicates. The angular basis may be chosen at each centre separately.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space planeAt)
open Bounds (Regular deviation Φ)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Sobolev (L2Class pairing)

abbrev cap (ν : Sphere) (r : ℝ) := Metric.closedBall ν r

theorem cap_area (ν : Sphere) {r : ℝ} (hr : 0 ≤ r) :
    Angular.σ (cap ν r) = ENNReal.ofReal (π * min r 2 ^ 2) := (CapArea.caps ν hr).2

theorem vector_pair {m : ℕ} (f g : L2Class 3 (EuclideanSpace ℂ (Fin m))) :
    pairing ℂ f g = ∫ x, ∑ i, f x i * star (g x i) := by
  rw [pairing,L2.inner_def]
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  rfl

structure Phase (g : Field) (u : Seed) (R₀ : ℝ) : Prop extends Regular g u where
  radius : 1 ≤ R₀
  exterior : ∀ x : Space, R₀ ≤ ‖x‖ → g x = 1

def A1 (u : Seed) (R₀ : ℝ) : Prop :=
  ∀ x : Space, R₀ ≤ ‖x‖ → ∀ w : Sphere, deviation u (x,w) = 0

def rho (g : Field) (x : Space) := (√(g x).det)⁻¹

def remainder (u : Seed) (ν : Sphere) (z : Space × Sphere) :=
  u z - ⟪Φ u ν z.1,z.2.val⟫

abbrev Frames := ∀ ν : Sphere, Plane ≃ₗᵢ[ℝ] planeAt ν

def frames : Frames := fun ν => (CapArea.frame ν).repr.symm

namespace Phase

variable {g : Field} {u : Seed} {R₀ : ℝ} (h : Phase g u R₀)
include h

theorem signed (σ : Sign) : Regular g (p u σ) := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus]
    exact h.toRegular
  rw [p,Optical.NormalData.signed_minus]
  have hn : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : Sphere => -w) := contMDiff_neg_sphere
  refine ⟨h.metric,(h.smooth.comp (contMDiff_fst.prodMk (hn.comp contMDiff_snd))).neg,?_⟩
  intro x w
  change fderiv ℝ (fun y => -u (y,-w)) x ≠ 0
  rw [fderiv_fun_neg,neg_ne_zero]
  exact h.regular x (-w)

theorem volume_eq : (Continuity.dV g).withDensity (fun x => ENNReal.ofReal (rho g x)) =
    volume := by
  have hp (x : Space) : 0 < √(g x).det := Real.sqrt_pos.mpr (h.metric.positive x).det_pos
  have he : (fun x => ENNReal.ofReal (rho g x)) =
      (fun x => (ENNReal.ofReal (√(g x).det))⁻¹) :=
    funext fun x => ENNReal.ofReal_inv_of_pos (hp x)
  rw [he,Continuity.dV]
  exact withDensity_inv_same h.metric.smooth.continuous.matrix_det.sqrt.measurable.ennreal_ofReal
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem prepared {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (ha : A1 u R₀) :
    Bounds.Prepared ε R₀ g u := by
  refine ⟨hε,h.metric,h.metric,h.radius,h.smooth,h.regular,h.exterior,?_⟩
  intro x hx w
  exact sub_eq_zero.mp (ha x hx w)

end Phase

structure Parameters where
  Cq : ℝ
  Cκ : ℝ
  threshold : ℝ
  q_nonneg : 0 ≤ Cq
  kappa_nonneg : 0 ≤ Cκ
  range : threshold ∈ Ioc (0:ℝ) 1
  small : Cκ * threshold ≤ 1/4

def roundC2 (f : Sphere → ℝ) :=
  ∑ j ∈ Finset.range 3, ⨆ w, ENNReal.ofReal (Coercivity.size f j w)

def A2 (Cq ε : ℝ) (u : Seed) : Prop :=
  (⨆ x, roundC2 (fun w => deviation u (x,w))) +
    (⨆ x, ⨆ w, ‖Optical.Dx (deviation u) w x‖ₑ) ≤ ENNReal.ofReal (Cq * ε)

def kappa (u : Seed) :=
  ⨆ x, ⨆ w, ‖fderiv ℝ (Φ u w) x - ContinuousLinearMap.id ℝ Space‖ₑ

def A3 (Cκ ε : ℝ) (u : Seed) : Prop :=
  (∀ w, ∃ d : Space ≃ₘ^1⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space, ⇑d = Φ u w) ∧
    kappa u ≤ ENNReal.ofReal (Cκ * ε) ∧ Cκ * ε ≤ 1/4

structure Comparison (P : Parameters) (ε R₀ : ℝ) (u : Seed) : Prop where
  size : ε ∈ Ioc 0 P.threshold
  affine : A1 u R₀
  close : A2 P.Cq ε u
  charts : A3 P.Cκ ε u

end Curvature.Initial.ScalarAssembly
