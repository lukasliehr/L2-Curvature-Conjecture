import Curvature.Optical.Buffer.FixedInput
import Curvature.Optical.Buffer.RayMeasure

/-!
# Common input and measures for centre rays

Definition `st:fd136-5:ray-input`. The two constants of a ray input are chosen with those of the
fixed input, before the slab and the cap. The bounds on `χ`, `d`, `κ̄`, `k`, `∇log n`, `∇b` and
`d_ωb` form the record `RayBase`. The last scalar estimate `RayExcess` is kept apart, since the
symbol estimates on a prepared buffer supply the record without it.
-/

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open PhaseSlab (slabVolume)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The form `χ_θ`, extended by the projection to the screen. -/
def chi (θ : Sphere) (p : ℝ × Space) : Form (ℝ × Space) := (B.phase.jet p θ).chi

/-- The covector `κ̄_θ = k(N_θ,·)|_{TP_θ} - d_{P_θ} log n`, extended by the projection. -/
def kappaBar (θ : Sphere) (p : ℝ × Space) : Lin (ℝ × Space) ℝ := (B.phase.jet p θ).U

/-- The scalar `d_θ = k(N_θ,N_θ) - N_θ(log n)`. -/
def dScalar (θ : Sphere) (p : ℝ × Space) : ℝ := (B.phase.jet p θ).d

/-- The second fundamental form of the slices, extended by the projection to the slice. -/
def second (p : ℝ × Space) : Form (ℝ × Space) :=
  (B.slab.k p).bilinearComp (.snd ℝ ℝ Space) (.snd ℝ ℝ Space)

/-- The observer length of a covector. -/
def covLength (p : ℝ × Space) (a : Lin (ℝ × Space) ℝ) : ℝ := PhaseSlab.size B.slab p (one a)

/-- The observer length of a bilinear form. -/
def formLength (p : ℝ × Space) (A : Form (ℝ × Space)) : ℝ := PhaseSlab.size B.slab p (two A)

theorem second_slice (p : ℝ × Space) (X Y : Space) : B.second p (0,X) (0,Y) = B.slab.k p X Y := rfl

/-- The defining formulas of `χ_θ`, `κ̄_θ` and `d_θ` with the screen projection `Π_θ`. -/
theorem screen_fields (θ : Sphere) (p : ℝ × Space) :
    (∀ X Y, B.chi θ p X Y = B.slab.metric p (B.slab.cov p (fun q => B.phase.L q θ)
      (B.phase.proj p θ X)) (B.phase.proj p θ Y)) ∧
    (∀ X, B.kappaBar θ p X = (B.phase.jet p θ).k (0,B.N p θ) (B.phase.proj p θ X) -
      diff (Time.Domain.closedInterval B.pos) (fun q => Real.log (B.slab.n q)) p
        (B.phase.proj p θ X)) ∧
    B.dScalar θ p = B.slab.k p (B.N p θ) (B.N p θ) -
      diff (Time.Domain.closedInterval B.pos) (fun q => Real.log (B.slab.n q)) p (0,B.N p θ) :=
  ⟨fun _ _ => rfl,fun _ => rfl,rfl⟩

end BufferSlab

/-- The choices of a ray input. The constants `H_ray, C_exc ≥ 1` are independent of the slab and the
cap. -/
structure RayChoices extends FixedChoices where
  Hray : ℝ
  Cexc : ℝ
  one_le_Hray : 1 ≤ Hray
  one_le_Cexc : 1 ≤ Cexc

/-- All fields of a ray input except the last scalar estimate. Here `ownNorm` and `secNorm` are the
norms over the faces and sections at the first angle, `areaQ ν` is the norm `L^∞_z L²_t` along the
centre rays, and differences of tensors use the projected screen extensions. -/
structure RayBase (q : RayChoices) (S η : ℝ) extends FixedInput q.toFixedChoices S η where
  ray_le : ∀ ν : Sphere,
    toBufferSlab.areaQ ν (fun p => ‖toBufferSlab.formLength p (toBufferSlab.chi ν p)‖ₑ) +
      toBufferSlab.areaQ ν (fun p => ‖toBufferSlab.dScalar ν p‖ₑ) +
      toBufferSlab.areaQ ν (fun p => ‖toBufferSlab.covLength p (toBufferSlab.kappaBar ν p)‖ₑ) ≤
        ENNReal.ofReal (q.Hray*η)
  db_small : ∀ t ∈ Icc 0 S, ∀ x θ, ‖toBufferSlab.db (t,x) θ‖ ≤ q.Hray*η
  chi_increment : ∀ (θ ν : Sphere) (δ : ℝ), ‖(θ : Space) - ν‖ ≤ δ → δ ≤ q.cF →
    toOpticalSlab.ownNorm 2 θ (fun p => ‖toBufferSlab.formLength p
      (toBufferSlab.chi θ p - toBufferSlab.chi ν p)‖ₑ) ≤ ENNReal.ofReal (q.Hray*η*δ)
  d_increment : ∀ (θ ν : Sphere) (δ : ℝ), ‖(θ : Space) - ν‖ ≤ δ → δ ≤ q.cF →
    toOpticalSlab.ownNorm 2 θ (fun p => ‖toBufferSlab.dScalar θ p - toBufferSlab.dScalar ν p‖ₑ) ≤
      ENNReal.ofReal (q.Hray*η*δ)
  chi_own : ∀ θ, toOpticalSlab.ownNorm 2 θ (fun p =>
    ‖toBufferSlab.formLength p (toBufferSlab.chi θ p)‖ₑ) ≤ ENNReal.ofReal (q.Hray*η)
  second_own : ∀ θ, toOpticalSlab.ownNorm 2 θ (fun p =>
    ‖toBufferSlab.formLength p (toBufferSlab.second p)‖ₑ) ≤ ENNReal.ofReal (q.Hray*η)
  lapse_own : ∀ θ, toOpticalSlab.ownNorm 2 θ (fun p =>
    ‖toOpticalSlab.gradLength (fun q => Real.log (slab.n q)) p‖ₑ) ≤ ENNReal.ofReal (q.Hray*η)
  b_section : ∀ θ, toOpticalSlab.secNorm 2 θ (fun p =>
    ‖toOpticalSlab.gradLength (fun q => toBufferSlab.b q θ) p‖ₑ) ≤ ENNReal.ofReal (q.Hray*η)

/-- The scalar estimate `‖(|H|² - C_exc η|H|)₊‖_{L²(dV)} ≤ C_exc η² r²` for `H = χ_ω - χ_ν` and
`r = |ω-ν| ≤ c_F`. -/
def RayExcess (q : RayChoices) {S η : ℝ} (D : FixedInput q.toFixedChoices S η) : Prop :=
  ∀ θ ν : Sphere, ‖(θ : Space) - ν‖ ≤ q.cF →
    eLpNorm (fun p => max (D.formLength p (D.chi θ p - D.chi ν p)^2 -
      q.Cexc*η*D.formLength p (D.chi θ p - D.chi ν p)) 0) 2 (slabVolume D.slab) ≤
        ENNReal.ofReal (q.Cexc*η^2*‖(θ : Space) - ν‖^2)

/-- Definition `st:fd136-5:ray-input`. -/
structure RayInput (q : RayChoices) (S η : ℝ) extends RayBase q S η where
  excess : RayExcess q toFixedInput

namespace FixedInput

variable {q : FixedChoices} {S η : ℝ} (D : FixedInput q S η)

include D in
/-- The time interval and the smallness satisfy `0 < S ≤ 1` and `0 < η ≤ 1`. -/
theorem scales : S ∈ Ioc (0:ℝ) 1 ∧ η ∈ Ioc (0:ℝ) 1 := ⟨⟨D.pos,D.S_le⟩,D.η_mem⟩

/-- `b_- ≤ b ≤ b_+`. -/
theorem b_bounds {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    D.b (t,x) θ ∈ Icc bMinus bPlus := by
  have h := abs_le.mp (D.b_near ht x θ)
  exact ⟨by unfold bMinus; linarith [h.1],by unfold bPlus; linarith [h.2]⟩

/-- Lemma `st:fd136-5:ray-measure` for a fixed input, the initial estimate. -/
theorem initial_norm (ν : Sphere) {G : Space → ℝ≥0∞} (hG : Measurable G) :
    eLpNorm (fun z : ℝ × Space => G z.2) 2 (D.rayMeasure ν) ≤
      ENNReal.ofReal (√bMinus)⁻¹ * eLpNorm G 2 (PhaseSlab.sliceVolume D.slab 0) :=
  BufferSlab.initial_le (fun x => (D.b_bounds (left_mem_Icc.mpr D.pos.le) x ν).1) hG

/-- Lemma `st:fd136-5:ray-measure` for a fixed input, the estimates along the centre rays. -/
theorem ray_norms (ν : Sphere) {P F : ℝ × Space → ℝ≥0∞}
    (hP : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict P))
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    D.srcNorm ν F ≤ D.rayMixed ν 2 2 F ∧
      D.rayMixed ν 2 2 F ≤ ENNReal.ofReal √(32/bMinus) * D.volNorm F ∧
      D.srcNorm ν (fun p => P p * F p) ≤
        ENNReal.ofReal √(32/bMinus) * D.areaQ ν P * D.volNorm F :=
  D.charts.ray_estimates (fun _ ht x => (D.b_bounds ht x ν).1) hP hF

end FixedInput
end Curvature.Optical.Buffer
