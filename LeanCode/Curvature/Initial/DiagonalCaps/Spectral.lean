import Curvature.Initial.ScalarAssembly.Polar
import Curvature.Sobolev.IntegerOrder

/-!
# Chordal caps and their spectral subspaces

Definition 62.7 (`st:initial-dd:caps`), (P1),(P2),(P4) and the input
of (P5). The radial interval can be empty, a singleton, or the whole
band. The chosen representative is zero on the entire complement of
the prescribed set, including the origin.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form)
open FIO (Scalar)
open Differentiate (unit)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

structure Caps where
  Λ : ℝ
  C₀ : ℝ
  c : ℝ
  centers : Set Sphere
  frequency : 1 ≤ Λ
  width : 2 ≤ C₀
  radius : 1 ≤ c
  small : c * (√Λ)⁻¹ ≤ 1/4

namespace Caps
variable (A : Caps)

def scale := (√A.Λ)⁻¹
def cap (ν : Sphere) := closedBall ν (A.c * A.scale)
def band := Icc (A.Λ / A.C₀) (A.C₀ * A.Λ)

theorem Λ_pos : 0 < A.Λ := zero_lt_one.trans_le A.frequency
theorem C₀_pos : 0 < A.C₀ := lt_of_lt_of_le (by norm_num) A.width
theorem scale_pos : 0 < A.scale := inv_pos.mpr (Real.sqrt_pos.mpr A.Λ_pos)
theorem cap_borel (ν : Sphere) : MeasurableSet (A.cap ν) := measurableSet_closedBall

theorem mem_cap (ν w : Sphere) : w ∈ A.cap ν ↔ ‖w.val - ν.val‖ ≤ A.c * A.scale := by
  rw [cap,mem_closedBall,Subtype.dist_eq,dist_eq_norm]

end Caps

structure Lattice (A : Caps) (C : ℝ) : Prop where
  positive : 0 < C
  count : ∀ ν ∈ A.centers, ∀ R : ℝ, 1 ≤ R →
    let annulus := {ν' ∈ A.centers | R * A.scale ≤ dist ν ν' ∧ dist ν ν' < 2 * R * A.scale}
    annulus.Finite ∧ (annulus.ncard : ℝ) ≤ C * R^2

structure Side (A : Caps) where
  center : Sphere
  member : center ∈ A.centers
  interval : Set ℝ
  borel : MeasurableSet interval
  convex : OrdConnected interval
  subset : interval ⊆ A.band

structure Pair (A : Caps) where
  left : Side A
  right : Side A
  L : ℝ
  lower : 4*A.c ≤ L
  separated : L * A.scale ≤ dist left.center right.center

namespace Pair
variable {A : Caps} (D : Pair A)

def distance := dist D.left.center D.right.center
def ratio := D.distance / A.scale

theorem distance_pos : 0 < D.distance :=
  lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by linarith [A.radius]) D.lower) A.scale_pos) D.separated

theorem ratio_eq : D.ratio = √A.Λ * D.distance := by rw [ratio,Caps.scale,div_inv_eq_mul,mul_comm]
theorem ratio_lower : D.L ≤ D.ratio := (le_div_iff₀ A.scale_pos).mpr D.separated

end Pair

namespace Side
variable {A : Caps} (D : Side A)

abbrev cap := A.cap D.center

def spectral := {ξ : Space | ‖ξ‖ ∈ D.interval ∧ unit ξ ∈ D.cap}

theorem spectral_borel : MeasurableSet D.spectral :=
  (D.borel.preimage measurable_norm).inter ((A.cap_borel D.center).preimage
    Differentiate.unit_measurable)

theorem norm_bounds {ξ : Space} (h : ξ ∈ D.spectral) :
    A.Λ / A.C₀ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ A.C₀ * A.Λ := D.subset h.1

theorem ne_zero {ξ : Space} (h : ξ ∈ D.spectral) : ξ ≠ 0 :=
  norm_pos_iff.mp ((div_pos A.Λ_pos A.C₀_pos).trans_le (D.norm_bounds h).1)

theorem spectral_polar (w : Sphere) {r : ℝ} (hr : 0 < r) :
    r • w.val ∈ D.spectral ↔ r ∈ D.interval ∧ w ∈ D.cap := by
  have hn : ‖r • w.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one]
  have he : unit (r • w.val) = w := by
    apply Subtype.ext
    rw [Differentiate.unit_apply (norm_pos_iff.mp (hn.symm ▸ hr)),hn,inv_smul_smul₀ hr.ne']
  simp only [spectral,mem_setOf,hn,he]

theorem finite : volume D.spectral < ⊤ := by
  refine (measure_mono (t := closedBall (0:Space) (A.C₀ * A.Λ)) ?_).trans_lt
    measure_closedBall_lt_top
  exact fun _ h => mem_closedBall_zero_iff.mpr (D.norm_bounds h).2

def inputs : Submodule ℂ Scalar where
  carrier := {f | ∀ᵐ ξ ∂volume, ξ ∉ D.spectral → f ξ = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 volume).mono fun _ he _ => he
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with ξ h₁ h₂ he hξ
    rw [he,Pi.add_apply,h₁ hξ,h₂ hξ,add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f] with ξ h he hξ
    rw [he,Pi.smul_apply,h hξ,smul_zero]

theorem bounded : D.inputs ≤ Bounds.D := by
  intro f hf
  change ∀ᵐ ξ ∂volume, ξ ∉ D.spectral → f ξ = 0 at hf
  exact ⟨_,mul_pos A.C₀_pos A.Λ_pos,
    hf.mono fun _ he hξ => he (fun h => hξ.not_ge (D.norm_bounds h).2)⟩

def includeInput : D.inputs →ₗ[ℂ] Bounds.D := Submodule.inclusion D.bounded

def rep (f : D.inputs) := D.spectral.indicator (⇑f.val)

theorem rep_measurable (f : D.inputs) : Measurable (D.rep f) :=
  (Lp.stronglyMeasurable f.val).measurable.indicator D.spectral_borel

theorem rep_off (f : D.inputs) {ξ : Space} (hξ : ξ ∉ D.spectral) : D.rep f ξ = 0 :=
  indicator_of_notMem hξ _

theorem rep_zero (f : D.inputs) : D.rep f 0 = 0 := D.rep_off f (fun h => D.ne_zero h rfl)

theorem rep_ae (f : D.inputs) : D.rep f =ᵐ[volume] f.val := by
  filter_upwards [f.property] with ξ he
  by_cases hz : ξ ∈ D.spectral
  · exact indicator_of_mem hz _
  exact (D.rep_off f hz).trans (he hz).symm

theorem rep_integrable (f : D.inputs) : Integrable (D.rep f) volume :=
  (Bounds.integrable (D.includeInput f)).congr (D.rep_ae f).symm

theorem l1_le (f : D.inputs) :
    (∫ ξ, ‖D.rep f ξ‖) ≤ √(volume.real D.spectral) * ‖f.val‖ := by
  let u := D.spectral.indicator (fun _ => (1:ℝ))
  have hu : MemLp u 2 volume := memLp_indicator_const _ D.spectral_borel _ (.inr D.finite.ne)
  have he : (∫ ξ, u ξ ^ 2) = volume.real D.spectral := by
    have hh : (fun ξ => u ξ ^ 2) = u := by
      funext ξ
      by_cases h : ξ ∈ D.spectral <;> simp [u,h]
    rw [hh,integral_indicator_const _ D.spectral_borel,smul_eq_mul,mul_one]
  have hf : (fun ξ => ‖D.rep f ξ‖) = fun ξ => u ξ * ‖f.val ξ‖ := by
    funext ξ
    by_cases h : ξ ∈ D.spectral <;> simp [rep,u,h]
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := u) (g := fun ξ => ‖f.val ξ‖) Real.HolderConjugate.two_two
    (.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (.of_forall fun _ => norm_nonneg _) (by simpa using hu)
    (by simpa using (Lp.memLp f.val).norm)
  rw [hf]
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,he,
    ← Sobolev.l2_norm_sq f.val,Real.sqrt_sq (norm_nonneg _)] using hb

end Side
end Curvature.Initial.DiagonalCaps
