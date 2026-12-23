import Curvature.Strategy.Provisional.WaveFlux.Identity

/-!
# Energy identity on a fixed signed region

Lemma `st:fd152-2:wave-flux`. For prefix inputs with the metric comparison `Λ`, every sign σ, angle
θ, real `a` and `0 ≤ r < s ≤ S`, the region `{-v_σ ≤ a, r ≤ t ≤ s}` satisfies the identity (H0)
for each smooth real test on the strip with compact differential support. The cap, face and bulk
integrals converge. In particular the labelled product has the energy balance of all its faces
over their own closed strips, as required for the wave data.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.Inputs

open Angular (Space Sphere)
open Atoms (Test bulk stress)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (Sign)
open ProductSlab (Window)
open WaveFlux (first last region)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- The closed strip `[r,s] × ℝ³`. -/
def strip {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hS : s ≤ S) : Window S :=
  ⟨r,s,hrs,Icc_subset_Icc hr hS⟩

/-- **Lemma** `st:fd152-2:wave-flux`. The identity (H0) on the region `{-v_σ ≤ a, r ≤ t ≤ s}`, for
every real `a`. All integrals converge. The flux is `½∫((Lf)² + |∇_Pf|²) n dt dA_t` over the level
`-v_σ = a`, with `L = T + σ∇u_σ/|∇u_σ|`. -/
theorem wave_flux (hc : Compared I.toFramed Λ) (σ : Sign) (θ : Sphere) (a : ℝ) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) (hS : s ≤ S) {f : (strip hr hrs hS).J × Space → ℝ}
    (hf : Test A f) :
    let W := strip hr hrs hS
    (∀ t ∈ ({first W,last W} : Set W.J), IntegrableOn (fun x => stress (g := I.labelled.metric W) f
      (t,x) ((I.labelled.setting W).e 0 (t,x)) ((I.labelled.setting W).e 0 (t,x)))
        (Optical.NormalizedPhase.Interval.slice t ⁻¹' region I W σ θ a)
        (I.labelled.μ (I.labelled.time W t))) ∧
    IntegrableOn (bulk (I.labelled.setting W) f) (region I W σ θ a) (I.labelled.vol W) ∧
    WaveFlux.flux I W σ θ a f < ⊤ ∧
    (I.labelled.cap W (region I W σ θ a) f (last W) : EReal) +
        (WaveFlux.flux I W σ θ a f : EReal) =
      ((I.labelled.cap W (region I W σ θ a) f (first W) -
        I.labelled.source W (region I W σ θ a) f : ℝ) : EReal) := by
  have h := WaveFlux.real_identity I hc σ θ a hf
  exact ⟨h.1,h.2.2.1,(WaveFlux.flux_eq I hc σ θ a hf).trans_lt ENNReal.ofReal_lt_top,
    WaveFlux.extended_identity I hc σ θ a hf⟩

/-- The energy balance of every face over its own closed strip. -/
theorem strip_balance (hc : Compared I.toFramed Λ) (W : Window S) : I.labelled.StripBalance W := by
  intro H f hf
  have h := WaveFlux.extended_identity I hc H.σ H.θ H.c hf
  have hR : H.own.region = region I H.window H.σ H.θ H.c :=
    Set.ext fun q => ⟨fun h => h.1,fun h => ⟨h,q.1.property⟩⟩
  have hm : H.own.measure = I.labelled.level H.window H.σ H.θ H.c := by
    rw [ProductSlab.Face.measure_eq]
    refine (congrArg _ (eq_univ_of_forall fun q => ?_)).trans Measure.restrict_univ
    exact q.1.property
  have hF : H.own.flux f = WaveFlux.flux I H.window H.σ H.θ H.c f := by
    rw [ProductSlab.Face.flux,hm]
    rfl
  rw [hR,hF]
  exact h

end Curvature.Strategy.Provisional.Inputs
