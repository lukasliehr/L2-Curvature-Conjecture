import Curvature.ProductSlab.ShortWave.Window
import Curvature.Recovery.SignedData

/-!
# The four frame derivatives of an entry and of the phases

For Theorem `st:a25-short-atoms:wave`. The derivatives `e₀ = n⁻¹∂_t` and `e_i` on the slab of the
short data are the frame derivatives of the normal product, for the entry φ and for the two phases.
On every slice the frame fields of the path of φ are its classical derivatives, so the bulk class
of a frame derivative of any extension of the path is over I the classical derivative of φ. The
kernel of the cut radial integrals is written with the phases and the frame of the product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open FixedPhase (capBirth capLabels capSign frameClass legField windowMask windowMask_joint
  windowed windowed_ae)
open Impulse (ShortChart clamp clamp_of cube windowIn)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (Graph differential)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ} (h : ShortChart D Λ K ε M η N)

section Classical

variable {φ : D.full.J × Space → ℝ} (hφ : SmoothScalar A φ)
include hφ

/-- The derivatives `e₀φ` and `e_iφ` on the slab are the frame derivatives of the product. -/
theorem slab_legs (j : Fin 4) (q : D.full.J × Space) :
    h.slab.product.legD j (lift φ) (incl q) =
      (Connection.D A ((D.setting D.full).e j) φ q : ℂ) := by
  have hf := lift_smooth (W := D.full) hφ
  refine Fin.cases ?_ (fun i => ?_) j
  · exact real_vel (W := D.full) hf (lift_incl φ) q h.chart.cut
  · refine Eq.trans ?_ (real_frame (D := D.toFramed) (W := D.full) hf (lift_incl φ) q i)
    have hs : DifferentiableAt ℝ (fun y => lift φ (q.1.val,y)) q.2 :=
      (Restart.Completed.slice_smooth (f := fun t x => lift φ (t,x)) hf q.1.2).differentiable
        (by simp) q.2
    exact (D.frameD_slice hs i).symm

theorem slab_legs_continuous (j : Fin 4) :
    ContinuousOn (h.slab.product.legD j (lift φ)) (strip 0 S) := by
  have hf : ContDiffOn ℝ ∞ (lift φ) (strip 0 S) := lift_smooth (W := D.full) hφ
  exact ((hf.continuousOn_fderivWithin (FixedPhase.strip_unique h.slab.lt) (by simp)).clm_apply
    (h.slab.product.leg_continuous j)).congr fun p hp =>
      h.slab.product.legD_eq h.slab.lt j hp (hf.differentiableOn (by simp) p hp)

end Classical

/-- The frame derivatives of the phases on the slab. -/
theorem slab_phase (σ : Sign) (θ : Sphere) (j : Fin 4) (q : D.full.J × Space) :
    h.slab.product.legD j (h.slab.product.u σ θ) (incl q) =
      Connection.D A ((D.setting D.full).e j) (D.phi D.full σ θ) q := by
  have he : D.phaseAt σ θ ∘ incl = D.phi D.full σ θ := funext (D.phaseAt_incl σ θ)
  have hf := D.phaseAt_smooth σ θ
  refine Fin.cases ?_ (fun i => ?_) j
  · exact D.phase_velocity h.chart.cut σ θ (p := incl q) q.1.2
  · have h₁ := D.d_incl (W := D.full) hf q i
    rw [he] at h₁
    refine Eq.trans ?_ h₁.symm
    have hs : DifferentiableAt ℝ (fun y => D.phaseAt σ θ (q.1.val,y)) q.2 :=
      (Restart.Completed.slice_smooth (f := fun t x => D.phaseAt σ θ (t,x)) hf
        q.1.2).differentiable (by simp) q.2
    exact (D.frameD_slice hs i).symm

/-- The branch `1_{s_γ ≤ t ≤ b} i(e_μu_{σ_γ,ω})G_γ(ω,u_{σ_γ,ω})` of a label and an angle. -/
def Data.branch (D : Data S) (I : Window S) (G : (capLabels I).Γ × (Sphere × ℝ) → ℂ) (μ : Fin 4)
    (q : D.full.J × Space) (z : (capLabels I).Γ × Sphere) : ℂ :=
  if capBirth I z.1 ≤ q.1.val ∧ q.1.val ≤ I.b then
    Complex.I * (Connection.D A ((D.setting D.full).e μ) (D.phi D.full (capSign I z.1) z.2) q : ℂ) *
      G (z.1,(z.2,D.phi D.full (capSign I z.1) z.2 q)) else 0

theorem kernel_branch (I : Window S) (G : (capLabels I).Γ × (Sphere × ℝ) → ℂ) (μ : Fin 4)
    (q : D.full.J × Space) (z : (capLabels I).Γ × Sphere) :
    h.slab.product.cutKernel μ (capBirth I) I.b (capSign I) G (z,incl q) = D.branch I G μ q z := by
  have h₁ := slab_phase h (capSign I z.1) z.2 μ q
  have h₂ : h.slab.product.u (capSign I z.1) z.2 (incl q) = D.phi D.full (capSign I z.1) z.2 q :=
    D.phaseAt_incl _ _ q
  rw [FixedPhase.Product.cutKernel,FixedPhase.Product.weight,FixedPhase.Product.level,h₁,h₂,
    windowMask,Data.branch,ite_mul,one_mul,zero_mul]
  rfl

section Phases

/-- The two phases of the product with their derivatives at fixed angles. -/
def _root_.Curvature.ProductSlab.Impulse.ShortChart.signedPhases :
    Recovery.SignedPhases A (D.metric D.full) (cutClock D.full.J) where
  u σ z := D.phi D.full σ z.2 z.1
  smooth σ := h.joint σ
  positive σ θ p := (D.phase D.full σ θ).slope_pos p

/-- For times at most b the integrand of the signed data is the branch of a spatial derivative. -/
theorem integrand_branch (I : Window S) (G : (capLabels I).Γ × (Sphere × ℝ) → ℂ) (i : Fin 3)
    {q : D.full.J × Space} (hq : q.1.val ≤ I.b) :
    h.signedPhases.integrand (capSign I) (capBirth I) G q ((D.setting D.full).e i.succ q) =
      D.branch I G i.succ q := by
  funext z
  have hc := h.signedPhases.component_eq (D.slab D.full) (capSign I z.1) (p := q) z.2
    ((D.setting D.full).e_clock i q)
  rw [Recovery.SignedPhases.integrand,hc,Data.branch]
  exact if_congr ⟨fun k => ⟨k,hq⟩,fun k => k.1⟩ rfl rfl

end Phases

namespace Entry

variable {φ : D.full.J × Space → ℝ} {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S}
  (H : Entry D.toFramed φ y F)
include H

/-- The spatial derivative and the velocity of the path on a slice. -/
theorem frame_value (t : D.full.J) (j : Fin 4) :
    (legField j).value h.slab t.val (y t) =ᵐ[volume]
      fun x => h.slab.product.legD j (lift φ) (t.val,x) := by
  have hl := slab_legs h H.smooth
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (H.velocity t).trans (.of_forall fun x => (hl 0 (t,x)).symm)
  · have hu : (Graph.position (y t)).value =ᵐ[volume] fun x => lift φ (t.val,x) :=
      (H.position t).trans (.of_forall fun x => (lift_incl φ (t,x)).symm)
    have k := (slice_gradient (W := D.full) H.lift_smooth t hu).1
    filter_upwards [k] with x hx
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (h.slab.e i (t.val,x))) hx

/-- Over a window the classes of the frame derivatives of every extension of the path are the
classical derivatives. -/
theorem window_class (I : Window S) {E : C(Icc 0 S, Graph (chartWeight η))}
    (hE : E.comp (windowIn I) = y.comp (windowIn I)) (L : ℝ) (j : Fin 4) :
    windowed Prod.fst I.a I.b (frameClass h.slab L (legField j) E)
      =ᵐ[h.slab.product.volumeOn (Impulse.cylinder S L)]
        fun p => windowMask I.a I.b p.1 * h.slab.product.legD j (lift φ) p := by
  have hm : AEStronglyMeasurable (fun p : Point 3 =>
      windowMask I.a I.b p.1 * h.slab.product.legD j (lift φ) p)
        (h.slab.product.volumeOn (Impulse.cylinder S L)) :=
    ((windowMask_joint I.b).comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
      (h.slab.product.measurable_on (slab_legs_continuous h H.smooth j)
        (FixedPhase.cylinder_strip L))
  have h₀ : ∀ᵐ p ∂h.slab.volumeOn (Impulse.cylinder S L), windowed Prod.fst I.a I.b
      (frameClass h.slab L (legField j) E) p =
        windowMask I.a I.b p.1 * h.slab.frameMap L (legField j) E p :=
    windowed_ae (μ := h.slab.product.volumeOn (Impulse.cylinder S L)) measurable_fst I.a I.b
      (frameClass h.slab L (legField j) E)
  refine h.slab.ext_slices L (Lp.aestronglyMeasurable _) hm ?_
  filter_upwards [h.slab.slices_of_ae L h₀,h.slab.frameMap_slices L (legField j) E,
    ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
  filter_upwards [h₁,h₂,ae_restrict_of_ae (H.frame_value h ⟨t,ht⟩ j)] with x k₁ k₂ k₃
  rw [k₁]
  by_cases hI : t ∈ Icc I.a I.b
  · refine congrArg (windowMask I.a I.b t * ·) (k₂.trans (Eq.trans ?_ k₃))
    have hc : clamp h.slab.lt t = ⟨t,ht⟩ := clamp_of h.slab.lt ⟨t,ht⟩
    have he : E ⟨t,ht⟩ = y ⟨t,ht⟩ :=
      congrArg (fun z : C(Icc I.a I.b, Graph (chartWeight η)) => z ⟨t,hI⟩) hE
    rw [hc,he]
    rfl
  · have h₃ : windowMask I.a I.b t = 0 := if_neg hI
    rw [h₃,zero_mul,zero_mul]

/-- The frame derivatives of every extension of the path are the classical derivatives at almost
every point over the window. -/
theorem window_frame (I : Window S) {E : C(Icc 0 S, Graph (chartWeight η))}
    (hE : E.comp (windowIn I) = y.comp (windowIn I)) (L : ℝ) (j : Fin 4) :
    ∀ᵐ p ∂h.slab.product.volumeOn (Impulse.cylinder S L), p.1 ∈ Icc I.a I.b →
      frameClass h.slab L (legField j) E p = h.slab.product.legD j (lift φ) p := by
  filter_upwards [H.window_class h I hE L j,
    windowed_ae (μ := h.slab.product.volumeOn (Impulse.cylinder S L)) measurable_fst I.a I.b
      (frameClass h.slab L (legField j) E)] with p h₁ h₂ hp
  have h₃ : windowMask I.a I.b p.1 = 1 := if_pos hp
  rw [h₂,h₃,one_mul,one_mul] at h₁
  exact h₁

end Entry

end Curvature.ProductSlab
