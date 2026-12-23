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
open FixedFace (BroadInputs FaceDirection TurnLength)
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

/-- A face of a buffer slab together with the broad record whose level `-v` of `U₋` it is. The slab
of the record has the same fields, and its phase `u₋` has the same values on the slab. -/
structure SignedFace (K Λ : ℝ) where
  {S h η : ℝ}
  B : BufferSlab S Λ
  charts : B.Charts 2
  broad : BroadInputs K Λ S h η
  face : Face
  product : SameSlab broad.slab.product B.slab
  phase : ∀ t ∈ Icc 0 S, ∀ x θ, broad.u minus (t,x,θ) = B.u (t,x,θ)
  size : η ∈ Ioc 0 1
  ray : h ≤ K*η

/-- The faces of the buffer of an angular prefix. -/
def AngularPrefix.signed {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η) (f : Face) : SignedFace P.Kb P.par.Λ where
  B := D.buffer.toBufferSlab
  charts := D.buffer.charts
  broad := D.broad
  face := f
  product := D.product
  phase t ht x θ := (D.phases t ht x θ).1
  size := D.size
  ray := D.chart.2.trans (min_le_left _ _)

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ) (e : planeAt F.face.θ) (he : ‖e‖ = 1)

/-- The broad record on the level `-v` of `U₋` at the angle of the face, with the same round basis
and the direction e. -/
def direction : FaceDirection K Λ F.S F.h F.η :=
  { F.broad with
    σ := minus, θ := F.face.θ, level := -F.face.v, a := F.face.a, v := e, unit := he }

/-- The increasing phase of the signed face is the buffer phase `u₋` on the slab. -/
theorem same : SamePhase (F.direction e he).wave F.B.phase where
  slab := F.product
  phase := fun t ht x θ => by
    have h₁ := F.phase t ht x θ
    change -(minus.val * F.broad.u minus (t,x,θ)) = F.B.u (t,x,θ)
    rw [← h₁]
    exact (congrArg Neg.neg (neg_one_mul _)).trans (neg_neg _)

/-- The optical chart is the signed chart after the reflection of the labels, `v ↦ -v` included. -/
theorem chart_eq {t : ℝ} (ht : t ∈ Icc 0 F.S) (y : X) :
    F.face.chart F.B (t,y) = (F.direction e he).point (t,-y) := by
  obtain ⟨φ,hφ⟩ := F.charts.diffeo t ht F.face.θ
  have hi : Function.Injective (Ψ F.B.neg t F.face.θ) := fun x x' hx => by
    rw [F.B.optical_neg,F.B.optical_neg,neg_inj,← hφ,← hφ] at hx
    exact φ.injective hx
  have hs : NormalData.slice (F.broad.U minus) t = NormalData.slice F.B.neg t :=
    funext fun z => (neg_one_mul _).trans (congrArg Neg.neg (F.phase t ht z.1 z.2))
  have h₁ : Ψ F.B.neg t F.face.θ (F.face.point F.B (t,y)) =
      label F.face.a (-F.face.v,-y) := by
    rw [F.B.optical_neg]
    change -Ψ F.B.u t F.face.θ (F.B.X F.face.θ (t,label F.face.a (F.face.v,y))) = _
    rw [F.charts.right F.face.θ ht,← map_neg]
    rfl
  have h₂ : Ψ F.B.neg t F.face.θ ((F.broad.chart minus F.face.a).Φ t (-F.face.v,-y)) =
      label F.face.a (-F.face.v,-y) := by
    have h₃ := (F.broad.inverse_slices minus F.face.a).right t ht (label F.face.a (-F.face.v,-y))
    have h₄ : Ψ (F.broad.U minus) t F.face.θ = Ψ F.B.neg t F.face.θ := by unfold Ψ; rw [hs]
    rw [F.broad.chart_apply minus F.face.a ht,← h₄]
    exact h₃
  exact Prod.ext rfl (hi (h₁.trans h₂.symm))

/-- A field with the size of a magnitude of the signed face has the same mixed norms. -/
theorem norm_direction {G : ℝ × Space → ℝ≥0∞} {m : TurnLength}
    (hG : ∀ q ∈ Icc 0 F.S ×ˢ (univ : Set Space),
      G q = ENNReal.ofReal ((F.direction e he).length m q)) :
    F.face.normT F.B G = (F.direction e he).norm univ .S m ∧
      F.face.normQ F.B G = (F.direction e he).norm univ .Q m := by
  have h₀ : ∀ t ∈ Icc 0 F.S, ∀ y, G (F.face.chart F.B (t,y)) =
      univ.indicator ((F.direction e he).magnitude m) (t,-y) := fun t ht y => by
    have hz : (t,-y) ∈ domain F.S := ⟨ht,mem_univ _⟩
    rw [indicator_univ,FaceDirection.magnitude,indicator_of_mem hz,← F.chart_eq e he ht]
    exact hG _ ⟨ht,mem_univ _⟩
  exact ⟨Face.normT_reflect h₀ _,Face.normQ_reflect h₀ _⟩

/-- A field with the length of a smooth field on the signed face has the same mixed norms, and Q is
the supremum over all labels. -/
theorem norm_field {G : ℝ × Space → ℝ≥0∞} {r : ℕ} {H : Sharp.Frame.SlabField 0 r}
    (hH : Sharp.Frame.Smooth F.S H) (hG : ∀ t ∈ Icc 0 F.S, ∀ y,
      G ((F.direction e he).point (t,y)) =
        ENNReal.ofReal ((F.direction e he).leaf.length H (t,y))) :
    F.face.normT F.B G = (F.direction e he).leaf.S H ∧
      F.face.normQ F.B G = (F.direction e he).leaf.Q H := by
  have h₀ : ∀ t ∈ Icc 0 F.S, ∀ y, G (F.face.chart F.B (t,y)) =
      (F.direction e he).leaf.extended H (t,-y) := fun t ht y => by
    rw [F.chart_eq e he ht]
    exact hG t ht (-y)
  rw [← PlaneEnergy.eval_S _ hH,← PlaneEnergy.eval_Q _ hH]
  exact ⟨Face.normT_reflect h₀ _,Face.normQ_reflect h₀ _⟩

end SignedFace

end Curvature.Optical.Buffer
