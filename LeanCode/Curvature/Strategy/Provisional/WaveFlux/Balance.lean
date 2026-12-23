import Curvature.ProductSlab.Completed.Strips
import Curvature.Strategy.Provisional.Ordinary.Flux
import Curvature.Strategy.Provisional.WaveFlux.Level

/-!
# The energy identity on a fixed signed region

Lemma `st:fd152-2:wave-flux`. For prefix inputs with a metric comparison, every sign, angle, real
level `a` and `0 ≤ r < s ≤ S`, the region `{-v_σ ≤ a, r ≤ t ≤ s}` satisfies the identity (H0) for
all smooth real tests on the strip with compact differential support. The divergence theorem of
the normal product is applied to the current `J^μ = -Q^{μν}T_ν`, whose cap flux is `Q(T,T)` and
whose lateral flux is `½((Lf)² + |∇_Pf|²)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.WaveFlux

open Angular (Space Sphere)
open Atoms (Test arraySq bulk differentialSupport stress)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.PhaseSlab (sliceVolume)
open ProductSlab (Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Flux
variable {S : ℝ} (D : ProductSlab.Data S) (W : Window S) (σ : Sign) (θ : Sphere)
    (f : W.J × Space → ℝ)

/-- The density `(Lf)² + |∇_Pf|²` of the flux through the levels of `w = -v_σ`. -/
def fluxDensity (q : W.J × Space) : ℝ :=
  mvfderiv A f q ((D.null W σ θ).L q) ^ 2 + (D.null W σ θ).angularLength f q ^ 2

theorem fluxDensity_nonneg (q : W.J × Space) : 0 ≤ fluxDensity D W σ θ f q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The lateral flux `Q(T,L) = ½((Lf)² + |∇_Pf|²)` of the energy current. -/
theorem stress_generator (q : W.J × Space) :
    stress (g := D.metric W) f q ((D.setting W).e 0 q) ((D.null W σ θ).L q) =
      (1/2) * fluxDensity D W σ θ f q := by
  let H : ProductSlab.Face D W := ⟨σ,θ,D.w W σ θ q,W.a,W.b,W.lt,Subset.rfl,q,rfl,q.1.property⟩
  have hr : mvfderiv A f q ((D.null W σ θ).L q) =
      (D.setting W).T f q + ∑ i, H.normalComp i q * (D.setting W).d f q i := H.ray_frame q f
  have hs : (D.null W σ θ).angularLength f q ^ 2 = arraySq ((D.setting W).d f q) -
      (∑ i, H.normalComp i q * (D.setting W).d f q i) ^ 2 := H.screen_frame q f
  have hL : D.metric W q ((D.setting W).e 0 q) ((D.null W σ θ).L q) = -1 := by
    rw [(D.setting W).e_zero,(D.setting W).metric.symm]
    exact (H.generator q).2.2.1
  have ht := (Atoms.stress_apply (g := D.metric W) f q ((D.setting W).e 0 q)
    ((D.setting W).e 0 q)).symm.trans (Atoms.stress_time (D.setting W) f q)
  rw [(D.setting W).gram,if_pos rfl] at ht
  change (D.setting W).T f q * (D.setting W).T f q - _ * -1 = _ at ht
  rw [Atoms.stress_apply,fluxDensity,hs,hL,hr]
  change (D.setting W).T f q * _ - _ = _
  linear_combination ht

end Flux

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ)
    {W : Window S} (σ : Sign) (θ : Sphere) (a : ℝ) {f : W.J × Space → ℝ}

/-- The generator of the levels in the normal labels is `T - ∇w/|∇w|`. -/
theorem generator_labels (q : W.J × Space) :
    dι q ((I.labelled.null W σ θ).L q) = (I.optical hc σ θ).generator (incl q) := by
  have hq : (incl q).1 ∈ Icc 0 S := W.sub q.1.property
  have h₁ : mfderiv A A (I.labelled.into W) q ((I.labelled.null W σ θ).L q) =
      (I.phases.signed σ θ).null.L (I.labelled.into W q) :=
    (ProductSlab.cut_etale (I.labelled.le W)).null_L (I.phases.signed σ θ).null
      (I.labelled.null W σ θ) q
  have h₂ := congrArg (dι (I.labelled.into W q)) h₁
  rw [ReferenceCut.cut_deriv] at h₂
  refine (h₂.trans (I.phases.signed_L σ θ (I.labelled.into W q))).trans
    ((generator_eq I.phases I.time I.vacuum I.maximal σ θ hq).symm.trans ?_)
  change I.T (incl q) + (0,-((I.product.rate (incl q) ((I.transported.phase σ).phase θ))⁻¹ •
    (I.transported.phase σ).gradU (incl q) θ)) = I.T (incl q) - (0,_)
  rw [show I.product.rate (incl q) ((I.transported.phase σ).phase θ) = _ from
    (I.transported.phase σ).rate_eq hq (mem_univ θ),sub_eq_add_neg]
  exact congrArg (I.T (incl q) + ·) (Prod.ext neg_zero.symm rfl)

/-- The two caps of the strip. -/
def last (W : Window S) : W.J := ⟨W.b,right_mem_Icc.mpr W.lt.le⟩

/-- The region `{-v_σ ≤ a}` of the strip. -/
def region (W : Window S) (σ : Sign) (θ : Sphere) (a : ℝ) : Set (W.J × Space) :=
  {q | I.labelled.w W σ θ q ≤ a}

/-- The energy density of a cap is the flux of the current. -/
theorem cap_labels (q : W.J × Space) :
    -(I.normalProduct hc).slab.metric (incl q) (currentField I.toGeometry W f (incl q))
      ((I.normalProduct hc).slab.T (incl q)) =
    stress (g := I.labelled.metric W) f q ((I.labelled.setting W).e 0 q)
      ((I.labelled.setting W).e 0 q) := by
  have h := current_pair (I.labelled.setting W) f q ((I.labelled.setting W).e 0 q)
  rw [metric_labels,current_labels,normal_labels] at h
  exact neg_eq_iff_eq_neg.mpr h

/-- The flux of the current through the levels. -/
theorem lateral_labels (q : W.J × Space) :
    -(I.normalProduct hc).slab.metric (incl q) (currentField I.toGeometry W f (incl q))
      ((I.optical hc σ θ).generator (incl q)) =
    (1/2) * fluxDensity I.labelled W σ θ f q := by
  have h := current_pair (I.labelled.setting W) f q ((I.labelled.null W σ θ).L q)
  rw [metric_labels,current_labels,generator_labels I hc,stress_generator] at h
  exact neg_eq_iff_eq_neg.mpr h

end Curvature.Strategy.Provisional.WaveFlux
