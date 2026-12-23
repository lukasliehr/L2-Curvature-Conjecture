import Curvature.Aggregation.PreparedPair.Rows
import Curvature.Aggregation.PreparedPair.SlabSeed

/-!
# The prepared pair in the second null adjoint

Definition `st:fd137-2:data`. The datum is the prepared pair of `st:fd144-2:pair` with its two
orders, measures and integrals `I`, `I_t`. The sizes are `m_σ = eγ_σ`, and the second radial input
is `h(ξ) = (Λ/λ)h₀(ξ)` on the annulus and zero elsewhere. In either order `F = f`, `G = f'`,
`F_N = NF`, `V = N'-sN`, `X' = (d_{P'}G)^♯`, `C = (λλ'q²)⁻¹`, `ℓ = ∇log n` and
`H = τ'-d'-2L'q/q`. The scalar, geometric and normal records of field (4) have `v = h₀`, `v₁ = h`,
`θ₀ = θ`, the common frame of the slices, the rank weights `D_m = C₀(Ac_*)^m(1+m)⁴` and the masses
of `h₀`. The spectral measures are finite, the physical measures are sigma-finite, and an absolutely
convergent integral over the full product is equal to its iterated integrals.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (secondCoefficient)

/-- The vector `X = (d_PG)^♯`, the metric dual of the differential of `G` on the plane `P = N^⊥` of
its own angle, extended by projection. -/
def PreparedPair.screenGradient {J : Time.Domain} {D : NormalSlab J Space Space}
    (P : SpherePhase D) (G : Event → Sphere → ℝ) (q : Event) (θ : Sphere) : Space :=
  Canonical.raise D q (Canonical.screenD P q θ fun p => G p θ)

open PreparedPair

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-- The size `m_σ = eγ_σ` of one cap. -/
def mass (m : Fin 2) : ℝ := d.e * d.γ m

/-- The radial input `h(ξ) = (Λ/λ)h₀(ξ)` on the annulus, zero elsewhere. -/
def radial : Space → ℂ :=
  (Spectral.annulus d.Λ).indicator fun ξ => ((d.Λ / ‖ξ‖ : ℝ) : ℂ) * d.pair.h ξ

/-- **Definition** `st:fd137-2:data`, the matched records. The scalar, geometric and normal records
of the pair have `v = h₀`, the radial input `v₁ = h`, the distance `θ₀ = θ`, the common frame of the
slices, which does not depend on the angles, and the weights `D_m = C₀(Ac_*)^m(1+m)⁴`. All masses
are those of `h₀`, so `m_ν m_ν' = E`. -/
theorem second_records : d.record.spectral.v = d.pair.h ∧
    (∀ m ξ, (d.record.cap m).datum.h (-1) ξ = d.radial ξ) ∧ d.record.gap = d.gap ∧
    d.record.frame = d.X.frame ∧
    (∀ k : ℕ, d.record.D k = κ.C * (κ.A * C.caps.c) ^ k * (1 + k) ^ 4) ∧
    (∀ m, d.γ m = √(∫ ξ, d.weight m (unit ξ) * ‖d.pair.h ξ‖ ^ 2)) ∧
    (∀ m, 0 ≤ d.mass m) ∧ d.mass 0 * d.mass 1 = d.E := by
  refine ⟨rfl,fun m ξ => ?_,rfl,rfl,fun _ => rfl,fun m => ?_,
    fun m => mul_nonneg d.sizes.2.2.1.le (d.sizes.2.2.2.1 m),?_⟩
  · change ((‖ξ‖ / d.Λ) ^ (-1:ℤ) : ℝ) * d.pair.h ξ = _
    rw [zpow_neg_one,inv_div]
    by_cases hξ : ξ ∈ Spectral.annulus d.Λ
    · rw [radial,indicator_of_mem hξ]
    · rw [radial,indicator_of_notMem hξ,d.spec.2.2.2.2.1.2.2 ξ (.inl hξ),mul_zero]
  · rw [← (d.record_eq.1 m).2.2.2]
    exact (d.pair.cap m).weighted_spec.2.2.2
  · rw [mass,mass,E]
    ring

/-- The fields of the rows of the second adjoint, for the scalar `F` in the first slot and `G` in
the second. The primed and unprimed null forms, torsions, `k₁` and nonaffinities are the ones of the
transport of `q`, extended by the projection of their own angle. -/
theorem second_fields {q : Event} (hq : q.1 ∈ Icc 0 d.S) (F G : Event → Sphere → ℝ)
    (θ θ' : Sphere) (l l' : ℝ) :
    let D := d.X.datum.slab
    let P := d.phase
    Canonical.normalSlope P (fun p => F p θ) θ q =
      diff d.X.time (fun p => F p θ) q ((0:ℝ),d.X.N q θ) ∧
    Canonical.V P q θ θ' = d.X.N q θ' - Canonical.s P q θ θ' • d.X.N q θ ∧
    (∀ Y, D.slice q (screenGradient P G q θ') Y =
      diff d.X.time (fun p => G p θ') q ((0:ℝ),PhaseSlab.projN P q θ' Y)) ∧
    PhaseSlab.projN P q θ' (screenGradient P G q θ') = screenGradient P G q θ' ∧
    D.slice q (screenGradient P G q θ') (d.X.N q θ') = 0 ∧
    Canonical.cPair P q θ θ' l l' = 1 / (l * l' * Canonical.q P q θ θ' ^ 2) ∧
    (∀ Y, D.slice q (Canonical.logGrad D q) Y =
      diff d.X.time (fun p => Real.log (D.n p)) q ((0:ℝ),Y)) ∧
    secondCoefficient P q θ θ' = d.X.tau q θ' - Canonical.nonaffinity P q θ' -
      2 * diff d.X.time (fun p => Canonical.q P p θ θ') q (d.X.L q θ') /
        Canonical.q P q θ θ' := by
  intro D P
  have h₁ (Y : Space) : D.slice q (screenGradient P G q θ') Y =
      diff d.X.time (fun p => G p θ') q ((0:ℝ),PhaseSlab.projN P q θ' Y) :=
    Canonical.raise_pair hq _ Y
  obtain ⟨-,h₂,-⟩ := Canonical.projection P hq (mem_univ θ') (d.X.N q θ')
  have h₃ : PhaseSlab.projN P q θ' (d.X.N q θ') = 0 := by
    have hu : D.slice q (d.X.N q θ') (d.X.N q θ') = 1 := PhaseSlab.normal_unit P hq (mem_univ θ')
    change d.X.N q θ' - D.slice q (d.X.N q θ') (d.X.N q θ') • d.X.N q θ' = 0
    rw [hu,one_smul,sub_self]
  have h₄ : D.slice q (screenGradient P G q θ') (d.X.N q θ') = 0 := by
    rw [h₁,h₃]
    exact map_zero _
  exact ⟨rfl,rfl,h₁,(Canonical.projection P hq (mem_univ θ') _).2.1 h₄,h₄,rfl,
    Canonical.logGrad_pair hq,rfl⟩

/-! ### The product integrals -/

/-- The two spectral measures are finite, and the physical measures `dV` and `dμ_t` are
sigma-finite. -/
theorem second_measures : (∀ m, volume (d.pair.annularCap m) < ⊤) ∧ d.frequencies univ < ⊤ ∧
    SigmaFinite d.X.dV ∧ ∀ t, SigmaFinite (d.X.sliceMeasure t) := by
  have h (m : Fin 2) : volume (d.pair.annularCap m) < ⊤ :=
    (measure_mono fun ξ hξ => mem_closedBall_zero_iff.mpr hξ.1.2).trans_lt
      (measure_closedBall_lt_top (x := (0:Space)) (r := 2 * d.Λ))
  refine ⟨h,?_,TransportCap.volume_sigmaFinite d.X.datum.slab,
    fun t => (PhaseSlab.sliceVolume_properties d.X.datum.slab t).2.2⟩
  rw [frequencies,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (h 0) (h 1)

variable {d} {μ : Measure Event} {B : Event → Space × Space → ℂ}

/-- For an absolutely convergent integral almost all sections converge absolutely in both orders,
and the integral over the full restricted product is equal to both iterated integrals. The frequency
integral may be taken first in `ξ'` and then in `ξ`. -/
theorem iterated [SFinite μ] (h : d.Admissible μ B) :
    (∀ᵐ q ∂μ, Integrable (d.density B q) d.frequencies) ∧
    (∀ᵐ z ∂d.frequencies, Integrable (fun q => d.density B q z) μ) ∧
    d.pair.pairing μ B = ∫ q, ∫ z, d.density B q z ∂d.frequencies ∂μ ∧
    d.pair.pairing μ B = ∫ z, ∫ q, d.density B q z ∂μ ∂d.frequencies ∧
    d.pair.pairing μ B = ∫ q, (∫ ξ in d.pair.annularCap 0, ∫ ξ' in d.pair.annularCap 1,
      d.density B q (ξ,ξ')) ∂μ := by
  have h₁ := pairing_integral h
  refine ⟨h.prod_right_ae,h.prod_left_ae,h₁.trans (integral_prod _ h),
    h₁.trans (integral_prod_symm _ h),(h₁.trans (integral_prod _ h)).trans ?_⟩
  exact integral_congr_ae (h.prod_right_ae.mono fun q hq => integral_prod _ hq)

/-- The iterated integrals of `I[A]` over the slab. -/
theorem I_iterated (h : d.Admissible d.X.dV B) :
    d.I B = ∫ q, ∫ z, d.density B q z ∂d.frequencies ∂d.X.dV ∧
    d.I B = ∫ z, ∫ q, d.density B q z ∂d.X.dV ∂d.frequencies :=
  haveI := d.physical.1.1
  ⟨(iterated h).2.2.1,(iterated h).2.2.2.1⟩

/-- The iterated integrals of `I_t[A]` over the slice `Σ_t`. -/
theorem It_iterated {t : ℝ} (ht : t ∈ Icc 0 d.S)
    (h : d.Admissible (PairChoice.timeFace d.X t) B) :
    d.It t B = ∫ x, ∫ z, d.density B (t,x) z ∂d.frequencies ∂d.X.sliceMeasure t ∧
    d.It t B = ∫ z, ∫ x, d.density B (t,x) z ∂d.X.sliceMeasure t ∂d.frequencies := by
  haveI := (d.physical.2 t ht).1
  have he : MeasurableEmbedding (Prod.mk t : Space → Event) :=
    MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id
  obtain ⟨-,-,h₁,h₂,-⟩ := iterated h
  exact ⟨h₁.trans (he.integral_map _),h₂.trans
    (integral_congr_ae (.of_forall fun z => he.integral_map _))⟩

end PairDatum
end Curvature.Aggregation
