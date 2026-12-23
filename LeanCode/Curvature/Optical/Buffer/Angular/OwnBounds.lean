import Curvature.Optical.Buffer.Angular.HessianNorm
import Curvature.Optical.Buffer.Angular.Fields
import Curvature.Optical.PhaseSlab.CutWeights

/-!
# Bounds on all own sections and faces

For the norms `X_ω` in `st:a19-angular-symbol:global`. A bound on the `L²(dA_t)` norms over all
sections at one angle is kept as a statement about real functions. It is monotone in the pointwise
size, additive for functions continuous on the slab, and passes to the faces with `dt dA_t` by
Tonelli's formula. A pointwise bound on a ball costs the area of the sections in the ball.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer.BufferSlab

open Angular (Space Sphere)
open Metric (closedBall)
open PhaseSlab (face face_ae planeBasis sectionArea)

variable {S Λ : ℝ} (B : BufferSlab S Λ) (θ : Sphere)

/-- The `L²(dA_t)` norms on all sections at the angle θ are at most `c`. -/
def SliceBound (f : ℝ × Space → ℝ) (c : ℝ) : Prop := ∀ t ∈ Icc 0 S, ∀ v,
  eLpNorm (fun x => f (t,x)) 2 (sectionArea B.phase t v θ) ≤ ENNReal.ofReal c

/-- The `L²(dt dA_t)` norms on all faces at the angle θ are at most `c`. -/
def FaceBound (f : ℝ × Space → ℝ) (c : ℝ) : Prop := ∀ v,
  eLpNorm f 2 (face B.phase v θ) ≤ ENNReal.ofReal c

variable {B θ} {f g : ℝ × Space → ℝ} {c d : ℝ}

theorem face_slab (v : ℝ) (θ : Sphere) :
    ∀ᵐ q ∂face B.phase v θ, q ∈ Icc 0 S ×ˢ (univ : Set Space) := by
  filter_upwards [face_ae B.phase (mem_univ θ) v] with q hq using ⟨hq.1,mem_univ _⟩

theorem SliceBound.mono (h : B.SliceBound θ g d) (hf : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
    |f p| ≤ |g p|) (hc : d ≤ c) : B.SliceBound θ f c := fun t ht v =>
  (eLpNorm_mono fun x => hf (t,x) ht).trans ((h t ht v).trans (ENNReal.ofReal_le_ofReal hc))

theorem FaceBound.mono (h : B.FaceBound θ g d) (hf : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
    |f p| ≤ |g p|) (hc : d ≤ c) : B.FaceBound θ f c := fun v => by
  refine (eLpNorm_mono_ae ?_).trans ((h v).trans (ENNReal.ofReal_le_ofReal hc))
  filter_upwards [face_slab v θ] with q hq using hf q hq.1

theorem SliceBound.smul (h : B.SliceBound θ f c) {a : ℝ} (ha : 0 ≤ a) :
    B.SliceBound θ (fun p => a * f p) (a * c) := fun t ht v => by
  refine (eLpNorm_const_smul_le (c := a) (f := fun x => f (t,x))).trans ?_
  rw [ENNReal.ofReal_mul ha,Real.enorm_of_nonneg ha]
  exact mul_le_mul_right (h t ht v) _

theorem FaceBound.smul (h : B.FaceBound θ f c) {a : ℝ} (ha : 0 ≤ a) :
    B.FaceBound θ (fun p => a * f p) (a * c) := fun v => by
  refine (eLpNorm_const_smul_le (c := a) (f := f)).trans ?_
  rw [ENNReal.ofReal_mul ha,Real.enorm_of_nonneg ha]
  exact mul_le_mul_right (h v) _

theorem SliceBound.add (hf : ContinuousOn f (Icc 0 S ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) (h : B.SliceBound θ f c) (h' : B.SliceBound θ g d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : B.SliceBound θ (fun p => f p + g p) (c + d) := fun t ht v => by
  refine (eLpNorm_add_le (slice_continuousOn hf ht).aestronglyMeasurable
    (slice_continuousOn hg ht).aestronglyMeasurable one_le_two).trans ?_
  rw [ENNReal.ofReal_add hc hd]
  exact add_le_add (h t ht v) (h' t ht v)

theorem face_measurable (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) (v : ℝ) :
    AEStronglyMeasurable f (PhaseSlab.face B.phase v θ) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (face_slab v θ)]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod .univ)

theorem FaceBound.add (hf : ContinuousOn f (Icc 0 S ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) (h : B.FaceBound θ f c) (h' : B.FaceBound θ g d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : B.FaceBound θ (fun p => f p + g p) (c + d) := fun v => by
  refine (eLpNorm_add_le (face_measurable hf v) (face_measurable hg v) one_le_two).trans ?_
  rw [ENNReal.ofReal_add hc hd]
  exact add_le_add (h v) (h' v)

/-- Bounds on the sections pass to the faces. -/
theorem SliceBound.face (h : B.SliceBound θ f c) (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
    B.FaceBound θ f c := fun v => by
  have h1 := PhaseSlab.OpticalSlab.ownNorm_le_secNorm (Q := B.toOpticalSlab) (p := 2) (θ := θ)
    (F := fun q => ‖f q‖ₑ) B.S_le two_ne_zero ENNReal.ofNat_ne_top
    (continuousOn_iff_continuous_restrict.mp hf).measurable.enorm
  have h2 : B.toOpticalSlab.secNorm 2 θ (fun q => ‖f q‖ₑ) ≤ ENNReal.ofReal c :=
    PhaseSlab.OpticalSlab.secNorm_le fun t ht v => (eLpNorm_enorm _).trans_le (h t ht v)
  exact (eLpNorm_enorm f).symm.trans_le ((le_iSup (fun v => eLpNorm (fun q => ‖f q‖ₑ) 2
    (PhaseSlab.face B.phase v θ)) v).trans (h1.trans h2))

theorem SliceBound.sec (h : B.SliceBound θ f c) :
    B.toOpticalSlab.secNorm 2 θ (fun q => ‖f q‖ₑ) ≤ ENNReal.ofReal c :=
  PhaseSlab.OpticalSlab.secNorm_le fun t ht v => (eLpNorm_enorm _).trans_le (h t ht v)

theorem FaceBound.own (h : B.FaceBound θ f c) :
    B.toOpticalSlab.ownNorm 2 θ (fun q => ‖f q‖ₑ) ≤ ENNReal.ofReal c :=
  iSup_le fun v => (eLpNorm_enorm _).trans_le (h v)

/-- The sum of the face and section norms of a function bounded by a continuous one. -/
theorem SliceBound.star (h : B.SliceBound θ g d) (hg : ContinuousOn g (Icc 0 S ×ˢ univ))
    (hf : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |f p| ≤ |g p|) (hc : 2*d ≤ c) (hd : 0 ≤ d) :
    B.toOpticalSlab.ownNorm 2 θ (fun q => ‖f q‖ₑ) +
      B.toOpticalSlab.secNorm 2 θ (fun q => ‖f q‖ₑ) ≤ ENNReal.ofReal c := by
  refine (add_le_add ((h.face hg).mono hf le_rfl).own (h.mono hf le_rfl).sec).trans ?_
  rw [← ENNReal.ofReal_add hd hd,← two_mul]
  exact ENNReal.ofReal_le_ofReal hc

/-- A bounded function with support in a ball. -/
theorem sliceBound_ball (h : B.Charts 2) {r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hf : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |f p| ≤ c) (h0 : ∀ p : ℝ × Space, r < ‖p.2‖ → f p = 0) :
    B.SliceBound θ f (c * (8*√Λ*r)) := fun t ht v => by
  rw [ENNReal.ofReal_mul hc]
  refine le_trans (eLpNorm_mono_enorm fun x => ?_)
    ((⟨v,θ,planeBasis θ⟩ : Face).ball_norm_le h ht hr (ENNReal.ofReal c))
  by_cases hx : x ∈ closedBall (0:Space) r
  · rw [indicator_of_mem hx,enorm_eq_self,Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hf (t,x) ht)
  · rw [h0 (t,x) (by simpa using hx),enorm_zero]
    exact zero_le

end Curvature.Optical.Buffer.BufferSlab
