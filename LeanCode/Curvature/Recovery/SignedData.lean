import Curvature.Atoms.Radial
import Curvature.Recovery.Labels
import Curvature.Strategy.Bootstrap.Phases
import Curvature.Strichartz.Parametrix.Phase

/-!
# Signed radial derivative data on a cut

Definition `st:fm178-1:signed-data`. The spatial frame derivatives of a real scalar are
superpositions of radial profiles on the levels of two phases. The labels are points and
subintervals of the time set, and a label acts from its birth time on. The identity is required
almost everywhere over a cut for a fixed measure of the slab. It passes to smaller cuts with the
same labels, births, coefficients and representatives. A cut at one time has measure zero.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere)
open Atoms.Radial (W product transform)
open Coarea (slope sliceGradient TemporalSlab)
open Strategy (Sign)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M]

/-- Two smooth real phases with nonzero slice gradient at every fixed angle. -/
structure SignedPhases (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (g : BilinearField I M)
    (t : M → ℝ) where
  u : Sign → M × Sphere → ℝ
  smooth : ∀ σ, SmoothScalar (I.prod (𝓡 2)) (u σ)
  positive : ∀ σ θ p, 0 < slope I g t (fun q => u σ (q,θ)) p

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M} {t : M → ℝ}

namespace SignedPhases

variable (Φ : SignedPhases I g t)

/-- The factor `b_σ = |∇u_σ|⁻¹`. -/
def b (σ : Sign) (p : M) (θ : Sphere) : ℝ := (slope I g t (fun q => Φ.u σ (q,θ)) p)⁻¹

/-- The unit field `N_σ = b_σ ∇u_σ`. -/
def N (σ : Sign) (p : M) (θ : Sphere) : TangentSpace I p :=
  Φ.b σ p θ • sliceGradient I g t (fun q => Φ.u σ (q,θ)) p

/-- The component `b_σ⁻¹ ⟨N_σ,v⟩` of the phase derivative. -/
def component (σ : Sign) (p : M) (θ : Sphere) (v : TangentSpace I p) : ℝ :=
  (Φ.b σ p θ)⁻¹ * g p (Φ.N σ p θ) v

theorem b_pos (σ : Sign) (p : M) (θ : Sphere) : 0 < Φ.b σ p θ := inv_pos.mpr (Φ.positive σ θ p)

/-- The contracted radial integrand of the labels, zero before the birth of the label. -/
def integrand {J : Set ℝ} {L : Labels J} (sign : L.Γ → Sign) (birth : L.Γ → ℝ)
    (G : L.Γ × (Sphere × ℝ) → ℂ) (p : M) (v : TangentSpace I p) (z : L.Γ × Sphere) : ℂ :=
  if birth z.1 ≤ t p then Complex.I * (Φ.component (sign z.1) p z.2 v : ℂ) *
    G (z.1,(z.2,Φ.u (sign z.1) (p,z.2))) else 0

/-- The phases of the bootstrap setting. -/
def ofPhases {S : Strategy.Slab} (P : Strategy.Phases S) : SignedPhases (𝓡∂ 4) S.g S.t where
  u := P.u
  smooth := P.smooth
  positive := P.positive

/-- Two phases of a parametrix with opposite signs. -/
def ofParametrix {u : Sign → M × Sphere → ℝ}
    (h : ∀ σ : Sign, Strichartz.Phase I g t σ.val (u σ)) : SignedPhases I g t where
  u := u
  smooth σ := (h σ).smooth
  positive σ θ p := (h σ).positive p θ

section Temporal

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [IsManifold I ∞ M] {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)

include h in
/-- On a slab the slope is positive exactly when the slice gradient does not vanish. -/
theorem positive_iff (f : M → ℝ) (p : M) :
    0 < slope I g t f p ↔ sliceGradient I g t f p ≠ 0 := by
  refine ⟨fun hp h₀ => ?_,fun hn => Real.sqrt_pos.mpr
    (h.spatial_positive (Dispersive.sliceGradient_tangent h f p) hn)⟩
  rw [Coarea.slope,h₀,map_zero,Real.sqrt_zero] at hp
  exact lt_irrefl _ hp

include h in
/-- For spatial directions `b_σ⁻¹ ⟨N_σ,v⟩` is the derivative of the phase at a fixed angle. -/
theorem component_eq (σ : Sign) {p : M} (θ : Sphere) {v : TangentSpace I p}
    (hv : mvfderiv I t p v = 0) :
    Φ.component σ p θ v = mvfderiv I (fun q => Φ.u σ (q,θ)) p v := by
  rw [← Dispersive.sliceGradient_pair h _ hv,component,N,map_smul (g p),smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ (Φ.b_pos σ p θ).ne']

end Temporal

end SignedPhases

variable [MeasurableSpace M]

/-- **Definition** `st:fm178-1:signed-data`. Here `m` is the slab measure, `e` the spatial frame,
`J` the time set of the slab and `K` the cut. The derivatives of the phases are taken at a fixed
angle. The integral over the labels and the angles is an integral for the product measure. -/
structure SignedData (Φ : SignedPhases I g t) (m : Measure M)
    (e : Fin 3 → ∀ p : M, TangentSpace I p) (J K : Set ℝ) (U : M → ℝ) where
  smooth : SmoothScalar I U
  labels : Labels J
  sign : labels.Γ → Sign
  birth : labels.Γ → ℝ
  measurable_sign : Measurable sign
  measurable_birth : Measurable birth
  birth_mem : ∀ γ, birth γ ∈ J
  f : labels.Γ → W
  strong : StronglyMeasurable f
  finite : ∫⁻ γ, ‖f γ‖ₑ ∂labels.ν < ⊤
  G : labels.Γ × (Sphere × ℝ) → ℂ
  measurable_G : Measurable G
  represents : ∀ᵐ γ ∂labels.ν, (fun z => G (γ,z)) =ᵐ[product] transform (f γ)
  identity : ∀ᵐ p ∂m.restrict (t ⁻¹' K), ∀ a,
    Integrable (Φ.integrand sign birth G p (e a p)) (labels.ν.prod Angular.σ) ∧
    (mvfderiv I U p (e a p) : ℂ) =
      ∫ z, Φ.integrand sign birth G p (e a p) z ∂labels.ν.prod Angular.σ

namespace SignedData

variable {Φ : SignedPhases I g t} {m : Measure M} {e : Fin 3 → ∀ p : M, TangentSpace I p}
  {J K : Set ℝ} {U : M → ℝ} (D : SignedData Φ m e J K U)

/-- The finite number `p_U = ∫ ‖λ² f_γ‖₂ dν`. -/
def budget : ℝ := ∫ γ, ‖D.f γ‖ ∂D.labels.ν

theorem integrable : Integrable D.f D.labels.ν := ⟨D.strong.aestronglyMeasurable,D.finite⟩

theorem budget_nonneg : 0 ≤ D.budget := integral_nonneg fun _ => norm_nonneg _

/-- The budget in terms of the weighted profiles `λ² f_γ`, for any representatives. -/
theorem budget_eq {φ : D.labels.Γ → Angular.Space → ℂ}
    (h : ∀ᵐ γ ∂D.labels.ν, (D.f γ).rep =ᵐ[volume] φ γ) :
    D.budget = ∫ γ, lpNorm (W.weight (φ γ)) 2 volume ∂D.labels.ν :=
  integral_congr_ae (h.mono fun _ h => W.norm_rep h)

theorem budget_enorm : ENNReal.ofReal D.budget = ∫⁻ γ, ‖D.f γ‖ₑ ∂D.labels.ν :=
  ofReal_integral_norm_eq_lintegral_enorm D.integrable

/-- The iterated form of the identity. The sections are integrable in the angle for almost every
label, and the angular integral is integrable in the label. -/
theorem iterated : ∀ᵐ p ∂m.restrict (t ⁻¹' K), ∀ a,
    (∀ᵐ γ ∂D.labels.ν, Integrable
      (fun θ => Φ.integrand D.sign D.birth D.G p (e a p) (γ,θ)) Angular.σ) ∧
    (mvfderiv I U p (e a p) : ℂ) =
      ∫ γ, ∫ θ, Φ.integrand D.sign D.birth D.G p (e a p) (γ,θ) ∂Angular.σ ∂D.labels.ν :=
  D.identity.mono fun _ h a => ⟨(h a).1.prod_right_ae,(h a).2.trans (integral_prod _ (h a).1)⟩

/-- The identity for every constant combination of the frame. Any coefficients at a point of the
conull set can be used, so this contracts the derivatives with an arbitrary array. -/
theorem contraction : ∀ᵐ p ∂m.restrict (t ⁻¹' K), ∀ c : Fin 3 → ℝ,
    Integrable (Φ.integrand D.sign D.birth D.G p (∑ a, c a • e a p))
      (D.labels.ν.prod Angular.σ) ∧
    ((∑ a, c a * mvfderiv I U p (e a p) : ℝ) : ℂ) =
      ∫ z, Φ.integrand D.sign D.birth D.G p (∑ a, c a • e a p) z
        ∂D.labels.ν.prod Angular.σ := by
  refine D.identity.mono fun p h c => ?_
  have he : Φ.integrand D.sign D.birth D.G p (∑ a, c a • e a p) = fun z =>
      ∑ a, (c a : ℂ) * Φ.integrand D.sign D.birth D.G p (e a p) z := by
    funext z
    unfold SignedPhases.integrand
    split_ifs with hb
    · have hc : Φ.component (D.sign z.1) p z.2 (∑ a, c a • e a p) =
          ∑ a, c a * Φ.component (D.sign z.1) p z.2 (e a p) := by
        simp only [SignedPhases.component,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hc,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_mul]
      ring
    · simp
  have hi (a : Fin 3) := (h a).1.const_mul (c a : ℂ)
  rw [he]
  refine ⟨integrable_finsetSum _ fun a _ => hi a,?_⟩
  rw [integral_finsetSum _ fun a _ => hi a,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul,← (h a).2,Complex.ofReal_mul]

/-- Restriction to a smaller cut. The labels, births, coefficients and representatives do not
change, also for births before the new left endpoint. -/
def restrict {K' : Set ℝ} (h : K' ⊆ K) : SignedData Φ m e J K' U :=
  { D with identity := ae_restrict_of_ae_restrict_of_subset (preimage_mono h) D.identity }

theorem restrict_fields {K' : Set ℝ} (h : K' ⊆ K) : (D.restrict h).labels = D.labels ∧
    (D.restrict h).budget = D.budget := ⟨rfl,rfl⟩

/-- A strongly measurable family with finite budget has a joint Borel representative of its
radial transforms. -/
theorem exists_representative {L : Labels J} {f : L.Γ → W} (hf : StronglyMeasurable f) :
    ∃ G : L.Γ × (Sphere × ℝ) → ℂ, Measurable G ∧
      ∀ᵐ γ ∂L.ν, (fun z => G (γ,z)) =ᵐ[product] transform (f γ) := by
  obtain ⟨G,hG,he⟩ := Atoms.Radial.joint (ν := L.ν) hf.aestronglyMeasurable
  exact ⟨G,hG,he.mono fun γ h => h.2 ▸ (Fourier.ProductL2.coe_slice h.1).symm⟩

end SignedData

section Null

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {P : J → Type*}
  [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
  (h : TemporalSlab (V := V) I g J t P j) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V) [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace V] [BorelSpace V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
  [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

include b in
/-- A cut at a single time has zero bulk measure `n dt dμ_t`. -/
theorem singleton_null (r : ℝ) : (h.dV a).restrict (t ⁻¹' {r}) = 0 := by
  have hm : MeasurableSet (t ⁻¹' {r}) :=
    h.clock.continuous.measurable (measurableSet_singleton r)
  rw [Measure.restrict_eq_zero,h.null_iff a b,h.joint_apply b hm]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
  refine (Measure.ae_ne volume r).mono fun s hs => ?_
  change h.slice b s (t ⁻¹' {r}) = 0
  by_cases hJ : s ∈ J.carrier
  · have he : j ⟨s,hJ⟩ ⁻¹' (t ⁻¹' {r}) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hs ((h.level ⟨s,hJ⟩ x).symm.trans hx)
    exact (h.slice_apply b ⟨s,hJ⟩ hm).trans (by rw [he,measure_empty])
  · rw [h.slice_outside b hJ]
    rfl

end Null

end Curvature.Recovery
