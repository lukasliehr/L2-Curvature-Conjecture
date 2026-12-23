import Curvature.Strategy.Provisional.AngularCharts.Product
import Curvature.Strategy.Provisional.CapAngular
import Curvature.Strategy.Provisional.JointPhase
import Curvature.Strategy.Provisional.Rows

/-!
# The two tests of the ray theorem on a prefix

For `st:fd152-2:angular-charts`. Bounds for the four fields `χ, d, κ̄, ζ` on every ray of one face
family and for the angular defects of its cap are the hypotheses of the quantitative ray theorem for
the normalized phase `v_σ` on the normal product. The phases `u_σ` are signed phases with the seed
`u_+(0)` as soon as they are reflections of each other at time zero.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Seed Sign plus minus signs signed)
open Optical.NormalizedPhase (InitialTest Phase Product RayTest SignedPhase length_sign scaled
  scaled_grad sign_mul)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-- The sum of the four norms of `χ, d, κ̄, ζ` in `L²([0,r],dt)` along a curve. -/
def raySum (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (r : ℝ) (γ : ℝ → Space) : ℝ≥0∞ :=
  ∑ i, eLpNorm (fun t => rayLengths T σ θ i (t,γ t)) 2 (volume.restrict (Icc 0 r))

/-- On every ray of a face the sum is at most the first row. -/
theorem raySum_le {σ : Sign} {θ : Sphere} {c : ℝ} {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) (r : ℝ) :
    raySum T σ θ r γ ≤ rayRow T σ θ c r := by
  have hQ {k : ℕ} (F : SlotField k) : eLpNorm (fun t => fieldLength T σ θ F (t,γ t)) 2
      (volume.restrict (Icc 0 r)) ≤ rayNorm T σ θ c r F :=
    le_iSup₂_of_le (f := fun (γ : ℝ → Space) (_ : IsRay T σ θ c γ) =>
      eLpNorm (fun t => fieldLength T σ θ F (t,γ t)) 2 (volume.restrict (Icc 0 r))) γ hγ le_rfl
  rw [raySum,Fin.sum_univ_four,rayRow]
  exact add_le_add (add_le_add (add_le_add (hQ _) (hQ _)) (hQ _)) (hQ _)

namespace UniformDatum
variable (h : UniformDatum T Λ) {σ : Sign} {r : ℝ}

/-- The ray condition is the ray test of the normalized phase. -/
theorem ray_test (hr : ∀ (θ : Sphere) (c : ℝ) (γ : ℝ → Space), IsRay T σ θ c γ →
    raySum T σ θ S γ ≤ ENNReal.ofReal r) :
    RayTest h.product (scaled σ (T.u σ)) (Icc 0 S) r := by
  intro θ F G hF x₀
  have hv : ∀ t ∈ Icc 0 S, ∀ x, rayVelocity T σ θ (t,x) =
      h.product.velocity (scaled σ (T.u σ)) θ (t,x) := fun t ht x =>
    congrArg (T.slab.n (t,x) • ·) (h.product_V (p := (t,x)) ht θ).symm
  have hγ : IsRay T σ θ (T.v σ (0,x₀) θ) fun t => F (t,x₀) := flow_ray (hF.congr hv) rfl
  refine le_trans (le_of_eq ?_) (hr θ _ _ hγ)
  have key (f g : Event → ℝ) (hfg : ∀ q : Event, q.1 ∈ Icc 0 S → f q = g q) :
      NormalizedPhase.rayNorm (Icc 0 S) F x₀ f =
        eLpNorm (fun t => g (t,F (t,x₀))) 2 (volume.restrict (Icc 0 S)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hfg _ ht
  have hn (q : Event) (hq : q.1 ∈ Icc 0 S) := h.product_norms (σ := σ) hq θ
  rw [key _ _ fun q hq => (hn q hq).1,key _ _ fun q hq => (hn q hq).2.1,
    key _ _ fun q hq => (hn q hq).2.2.1,key _ _ fun q hq => (hn q hq).2.2.2,raySum,
    Fin.sum_univ_four]
  rfl

/-- The angular defects on the cap give the initial test. -/
theorem initial_test {M : ℝ} (hM : ∀ (θ : Sphere) (x : Space), |Real.log (T.b σ (0,x) θ)| +
      ‖angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ‖ +
        ‖angularGram T σ (0,x) θ - innerSL ℝ‖ ≤ M) (hr : M ≤ r) :
    InitialTest h.product (scaled σ (T.u σ)) r := by
  intro x θ
  have hp : ((0,x) : Event).1 ∈ Icc 0 S := zero_time T
  have hb : h.product.b (scaled σ (T.u σ)) (0,x) = T.b σ (0,x) :=
    funext fun ν => h.product_b hp ν
  have hV : h.product.V (scaled σ (T.u σ)) (0,x) = T.V σ (0,x) :=
    funext fun ν => h.product_V hp ν
  have hq : h.product.q (scaled σ (T.u σ)) (0,x) θ =
      angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ := by
    rw [Product.q,hb]
  have hG : h.product.gramDefect (scaled σ (T.u σ)) (0,x) θ =
      ‖angularGram T σ (0,x) θ - innerSL ℝ‖ := by
    rw [Product.gramDefect,Product.G,Product.W,hV,product_slice]
    rfl
  have h₀ := hM θ x
  have h₁ := abs_nonneg (Real.log (T.b σ (0,x) θ))
  have h₂ := ContinuousLinearMap.opNorm_nonneg (angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ)
  have h₃ := ContinuousLinearMap.opNorm_nonneg (angularGram T σ (0,x) θ - innerSL ℝ)
  rw [hb,hq,hG]
  constructor <;> linarith

/-- The phases are signed phases with the seed `u_+(0)` if they are reflections of each other at
time zero. -/
theorem signed_phase (hs : ∀ (x : Space) (θ : Sphere), T.u minus (0,x,θ) = -T.u plus (0,x,-θ))
    (σ : Sign) : SignedPhase h.product (fun q => T.u plus (0,q.1,q.2)) σ (T.u σ) := by
  have hN := h.normalized_phase σ
  have hl {q : Event} (hq : q ∈ h.product.slab) (θ : Sphere) :
      h.product.length q (h.product.grad (scaled σ (T.u σ)) q θ) =
        h.product.length q (h.product.grad (T.u σ) q θ) := by
    rw [scaled_grad (T.smooth σ) hq,length_sign]
  have hT (q : Event) (θ : Sphere) : h.product.TU (scaled σ (T.u σ)) q θ =
      σ.val * h.product.TU (T.u σ) q θ := by
    rw [Product.TU,Product.TU]
    change _ * derivWithin (fun s => σ.val * T.u σ (s,q.2,θ)) (Icc 0 S) q.1 = _
    rw [derivWithin_const_mul_field]
    ring
  refine ⟨T.smooth σ,fun q hq θ => ?_,fun q hq θ => ?_,fun x θ => ?_⟩
  · rw [← hl hq θ]
    exact hN.length_pos hq θ
  · have he := hN.equation q hq θ
    rw [hT,hl hq θ] at he
    calc h.product.TU (T.u σ) q θ = σ.val * (σ.val * h.product.TU (T.u σ) q θ) := by
          rw [← mul_assoc,sign_mul,one_mul]
      _ = _ := by rw [he]; ring
  · rcases signs σ with rfl | rfl
    · rw [NormalData.signed_plus]
    · rw [NormalData.signed_minus]
      exact hs x θ

end UniformDatum

end Curvature.Strategy.Provisional
