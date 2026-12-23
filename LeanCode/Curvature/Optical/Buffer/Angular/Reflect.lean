import Curvature.Optical.Buffer.Angular.Prefix
import Curvature.Optical.Buffer.FaceCompare
import Curvature.Optical.Buffer.Original
import Curvature.Optical.Estimates.RayRepresentatives
import Curvature.Optical.FixedFace.Broad.ShearTransfer

/-!
# The optical face as a face of the signed phase

For `st:fd093-1:sharp`, `st:fd093-1:first` and `st:fd115-1:ordinary`. The level v of `u₋` is the
level `-v` of the signed phase `U₋ = -u₋`, and the optical chart is the signed chart after the
reflection `y ↦ -y`. The increasing phase of the signed face is `u₋` itself, so all geometric
fields agree on the slab and the mixed norms are the same.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry
open Cylinder (Base domain)
open FixedFace (FaceDirection TurnLength)
open NormalData (Ψ minus)
open NormalizedPhase (label)
open Sharp (X time)

namespace Face

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (f : Face) {F : ℝ × Space → ℝ≥0∞} {G : Base → ℝ≥0∞}

section Reflect

variable {f} (h : ∀ t ∈ Icc 0 S, ∀ y, F (f.chart B (t,y)) = G (t,-y))
include h

theorem timeSup_reflect (y : X) : timeSup S (F ∘ f.chart B) y = timeSup S G (-y) :=
  essSup_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => h t ht y)

theorem timeSquare_reflect (y : X) : timeSquare S (F ∘ f.chart B) y = timeSquare S G (-y) :=
  congrArg (· ^ (1/2:ℝ)) (setLIntegral_congr_fun measurableSet_Icc fun t ht =>
    congrArg (· ^ (2:ℝ)) (h t ht y))

/-- The norm of `L²_yL^∞_t` is invariant under the reflection of the labels. -/
theorem normT_reflect (w : ℝ × X → ℝ) : f.normT B F = ChartNorm.S.eval S w G := by
  rw [normT,ChartNorm.eval,ChartNorm.eval]
  simp_rw [timeSup_reflect h]
  rw [lintegral_neg_eq_self (fun y => timeSup S G y ^ (2:ℝ))]

/-- The norm of `L^∞_yL²_t` is invariant under the reflection of the labels. -/
theorem normQ_reflect (w : ℝ × X → ℝ) : f.normQ B F = ChartNorm.Q.eval S w G := by
  have he : timeSquare S (F ∘ f.chart B) = timeSquare S G ∘ MeasurableEquiv.neg X :=
    funext (timeSquare_reflect h)
  rw [normQ,ChartNorm.eval,ChartNorm.eval,he,
    ← (MeasurableEquiv.neg X).measurableEmbedding.essSup_map_measure]
  exact congrArg (essSup _) (Measure.map_neg_eq_self volume)

end Reflect

/-- The size of a covariant screen tensor on the face, with values in `[0,∞]`. -/
def screenSize (B : BufferSlab S Λ) {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ)
    (q : ℝ × Space) : ℝ≥0∞ := ENNReal.ofReal (B.phase.size q f.θ (T q))

/-- The absolute value of a function, with values in `[0,∞]`. -/
def absSize (g : ℝ × Space → ℝ) (q : ℝ × Space) : ℝ≥0∞ := ENNReal.ofReal |g q|

/-- For continuous lengths Q is the supremum over all labels. -/
theorem normQ_iSup (H : B.Charts A) {ℓ : ℝ × Space → ℝ} (h0 : ∀ q, 0 ≤ ℓ q)
    (hℓ : ContinuousOn ℓ (Icc 0 S ×ˢ univ)) :
    f.normQ B (fun q => ENNReal.ofReal (ℓ q)) =
      ⨆ y, timeSquare S ((fun q => ENNReal.ofReal (ℓ q)) ∘ f.chart B) y := by
  have hc : ContinuousOn (fun z => ℓ (f.chart B z)) (Icc 0 S ×ˢ univ) :=
    hℓ.comp (f.chart_diffeo H).1.continuousOn fun z hz => ⟨hz.1,mem_univ _⟩
  have he (y : X) : timeSquare S ((fun q => ENNReal.ofReal (ℓ q)) ∘ f.chart B) y =
      ENNReal.ofReal (RayRepresentatives.rayL2 S (fun z => ℓ (f.chart B z)) y) := by
    rw [RayRepresentatives.rayL2_eLpNorm hc,timeSquare_eq]
    exact PlaneEnergy.extended_norm (fun t => h0 _) 2
  rw [normQ,ChartNorm.eval,funext he]
  simp_rw [RayRepresentatives.rayL2_eLpNorm hc]
  rw [RayRepresentatives.rayL2_sup B.pos.le hc,eLpNorm_exponent_top,eLpNormEssSup]
  refine congrArg (essSup · volume) (funext fun y => ?_)
  rw [← RayRepresentatives.rayL2_eLpNorm hc]
  exact (Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm

end Face

namespace AngularPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η) (f : Face) (e : planeAt f.θ) (he : ‖e‖ = 1)

/-- The broad record on the level `-v` of `U₋` at the angle of the face, with the same round basis
and the direction e. -/
def direction : FaceDirection P.Kb P.par.Λ S h η :=
  { D.broad with σ := minus, θ := f.θ, level := -f.v, a := f.a, v := e, unit := he }

/-- The increasing phase of the signed face is the buffer phase `u₋` on the slab. -/
theorem same : SamePhase (D.direction f e he).wave D.buffer.phase where
  slab := D.product
  phase := fun t ht x θ => by
    have h₁ := (D.phases t ht x θ).1
    change -(minus.val * D.broad.u minus (t,x,θ)) = D.buffer.u (t,x,θ)
    rw [← h₁]
    exact (congrArg Neg.neg (neg_one_mul _)).trans (neg_neg _)

/-- The optical chart is the signed chart after the reflection of the labels, `v ↦ -v` included. -/
theorem chart_eq {t : ℝ} (ht : t ∈ Icc 0 S) (y : X) :
    f.chart D.buffer.toBufferSlab (t,y) = (D.direction f e he).point (t,-y) := by
  obtain ⟨φ,hφ⟩ := D.buffer.charts.diffeo t ht f.θ
  have hi : Function.Injective (Ψ D.buffer.neg t f.θ) := fun x x' hx => by
    rw [D.buffer.optical_neg,D.buffer.optical_neg,neg_inj,← hφ,← hφ] at hx
    exact φ.injective hx
  have hs : NormalData.slice (D.broad.U minus) t = NormalData.slice D.buffer.neg t :=
    funext fun z => (neg_one_mul _).trans (congrArg Neg.neg (D.phases t ht z.1 z.2).1)
  have h₁ : Ψ D.buffer.neg t f.θ (f.point D.buffer.toBufferSlab (t,y)) = label f.a (-f.v,-y) := by
    rw [D.buffer.optical_neg]
    change -Ψ D.buffer.u t f.θ (D.buffer.X f.θ (t,label f.a (f.v,y))) = _
    rw [D.buffer.charts.right f.θ ht,← map_neg]
    rfl
  have h₂ : Ψ D.buffer.neg t f.θ ((D.broad.chart minus f.a).Φ t (-f.v,-y)) =
      label f.a (-f.v,-y) := by
    have h₃ := (D.broad.inverse_slices minus f.a).right t ht (label f.a (-f.v,-y))
    have h₄ : Ψ (D.broad.U minus) t f.θ = Ψ D.buffer.neg t f.θ := by unfold Ψ; rw [hs]
    rw [D.broad.chart_apply minus f.a ht,← h₄]
    exact h₃
  exact Prod.ext rfl (hi (h₁.trans h₂.symm))

/-- A field with the size of a magnitude of the signed face has the same mixed norms. -/
theorem norm_direction {F : ℝ × Space → ℝ≥0∞} {m : TurnLength}
    (hF : ∀ q ∈ Icc 0 S ×ˢ (univ : Set Space),
      F q = ENNReal.ofReal ((D.direction f e he).length m q)) :
    f.normT D.buffer.toBufferSlab F = (D.direction f e he).norm univ .S m ∧
      f.normQ D.buffer.toBufferSlab F = (D.direction f e he).norm univ .Q m := by
  have h₀ : ∀ t ∈ Icc 0 S, ∀ y, F (f.chart D.buffer.toBufferSlab (t,y)) =
      univ.indicator ((D.direction f e he).magnitude m) (t,-y) := fun t ht y => by
    have hz : (t,-y) ∈ domain S := ⟨ht,mem_univ _⟩
    rw [indicator_univ,FaceDirection.magnitude,indicator_of_mem hz,← D.chart_eq f e he ht]
    exact hF _ ⟨ht,mem_univ _⟩
  exact ⟨Face.normT_reflect h₀ _,Face.normQ_reflect h₀ _⟩

/-- A field with the length of a field of the first order on the signed face has the same mixed
norms, and Q is the supremum over all labels. -/
theorem norm_first {F : ℝ × Space → ℝ≥0∞} {i : Fin 7}
    (hF : ∀ t ∈ Icc 0 S, ∀ y, F ((D.direction f e he).point (t,y)) =
      ENNReal.ofReal ((D.direction f e he).leaf.length ((D.direction f e he).first i) (t,y))) :
    f.normT D.buffer.toBufferSlab F =
        (D.direction f e he).leaf.S ((D.direction f e he).first i) ∧
      f.normQ D.buffer.toBufferSlab F =
        (D.direction f e he).leaf.Q ((D.direction f e he).first i) := by
  have h₀ : ∀ t ∈ Icc 0 S, ∀ y, F (f.chart D.buffer.toBufferSlab (t,y)) =
      (D.direction f e he).leaf.extended ((D.direction f e he).first i) (t,-y) := fun t ht y => by
    rw [D.chart_eq f e he ht]
    exact hF t ht (-y)
  rw [← PlaneEnergy.eval_S _ ((D.direction f e he).first_smooth i),
    ← PlaneEnergy.eval_Q _ ((D.direction f e he).first_smooth i)]
  exact ⟨Face.normT_reflect h₀ _,Face.normQ_reflect h₀ _⟩

end AngularPrefix

end Curvature.Optical.Buffer
