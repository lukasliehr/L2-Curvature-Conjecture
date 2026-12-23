import Curvature.Initial.PhysicalSeed
import Curvature.Strategy.Provisional.CapTransfer

/-!
# Signed charts before the Cauchy estimates

Lemma `st:fd152-3:cap-charts`. The seed of a cap input is the physical seed of the selected angular
estimates for the same strip preparation and the same gluing cutoff. Its two signed orderings are
`a_- = U` and `a_+(x,ω) = -U(x,-ω)`. For small size, including zero, they have the gradient bounds
and the global angular charts of the physical seed.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ContDiff ENNReal Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.Inversion (Seed)
open Initial.PhysicalSeed (PhaseFields)
open Optical
open Optical.NormalData (ChartBounds Sign signed plus minus signs signed_plus signed_minus)
open Optical.PreparedInitial (M₀)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

/-- The two signed cap seeds `a_- = U` and `a_+(x,ω) = -U(x,-ω)`. -/
def signedSeed (U : Seed) (σ : Sign) : Seed := if σ.val = 1 then fun z => -U (z.1,-z.2) else U

section Signs
variable (U : Seed)

theorem signedSeed_plus : signedSeed U plus = fun z => -U (z.1,-z.2) := if_pos rfl

theorem signedSeed_minus : signedSeed U minus = U := if_neg (by norm_num [minus])

/-- The signed seeds are the two orderings of `U`. -/
theorem signedSeed_eq (σ : Sign) : ∃ τ : Sign, signedSeed U σ = signed U τ := by
  rcases signs σ with rfl | rfl
  · exact ⟨minus,(signedSeed_plus U).trans (signed_minus U).symm⟩
  · exact ⟨plus,(signedSeed_minus U).trans (signed_plus U).symm⟩

/-- `σa_σ(x,ω) = -U(x,-σω)`, the value at time zero of the phase with constant time orientation. -/
theorem signedSeed_value (σ : Sign) (x : Space) (θ : Sphere) :
    σ.val * signedSeed U σ (x,θ) = -U (x,seedArgument σ θ) := by
  rcases signs σ with rfl | rfl
  · rw [signedSeed_plus,seedArgument_plus]
    exact one_mul _
  · rw [signedSeed_minus,seedArgument_minus]
    exact neg_one_mul _

end Signs

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:fd152-3:cap-charts`. For a common cap preparation there is `a_S ∈ (0,ε_g]` such
that for every cap input of size at most `a_S`, including zero, the seeds `a_- = U` and
`a_+(x,ω) = -U(x,-ω)` are smooth with `3/4 ≤ |D_xa_σ| ≤ 5/4` and finite spatial Hessian bounds, and
at each angle `(a_σ,d_ωa_σ)` is a smooth diffeomorphism of `ℝ³` onto `ℝ × T*_ω𝕊²` whose
differential and inverse differential have norm at most two. The Hessian bound depends on the
input. -/
theorem cap_charts (P : Preparation p) : ∃ aS ∈ Ioc (0:ℝ) P.threshold,
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ aS →
      ∃ K : ℝ, ∀ σ : Sign, PhaseFields (signedSeed (P.U D hs) σ) K := by
  obtain ⟨M,hM,δ,hδ,he⟩ := SelectedAngular.uniform P.seed.strip
  let W : SelectedSeed.Selection P.parameters := ⟨P.seed.strip,rfl,M,δ,hM,hδ,he⟩
  refine ⟨W.εS,⟨W.positive,W.below⟩,fun D hs ht => ⟨M₀ (P.U D hs),fun σ => ?_⟩⟩
  obtain ⟨τ,hτ⟩ := signedSeed_eq (P.U D hs) σ
  rw [hτ]
  exact (W.all_sizes D ht P.basis).signed τ

/-- The same conclusions written out. -/
theorem cap_charts_fields (P : Preparation p) : ∃ aS ∈ Ioc (0:ℝ) P.threshold,
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ aS → ∀ σ : Sign,
      ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (signedSeed (P.U D hs) σ) ∧
      (∀ w x, ‖Dx (signedSeed (P.U D hs) σ) w x‖ ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∃ K : ℝ, ∀ w x, ‖Dxx (signedSeed (P.U D hs) σ) w x‖ ≤ K) ∧
      ∀ θ : Sphere, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
        (∀ x, e x = WithLp.toLp 2 (signedSeed (P.U D hs) σ (x,θ),
          angular (signedSeed (P.U D hs) σ) θ x)) ∧
        (∀ x, ‖fderiv ℝ e x‖ ≤ 2) ∧ ∀ q, ‖fderiv ℝ e.symm q‖ ≤ 2 := by
  obtain ⟨aS,ha,H⟩ := cap_charts P
  refine ⟨aS,ha,fun D hs hd σ => ?_⟩
  obtain ⟨K,hK⟩ := H D hs hd
  refine ⟨(hK σ).smooth,(hK σ).gradient,⟨K,(hK σ).hessian⟩,fun θ => ?_⟩
  obtain ⟨e,h₁,h₂,h₃⟩ := (hK σ).charts θ
  exact ⟨e,fun x => congrFun h₁ x,h₂,h₃⟩

end Curvature.Strategy.Provisional
