import Curvature.Aggregation.CapOperators
import Curvature.Optical.Buffer.FixedInput
import Curvature.Optical.Buffer.Frame
import Curvature.TransportCap.Cap

/-!
# Unweighted data for a fixed cap

Definition `st:fd136-4:fixed-data`. A record consists of a fixed-cap input, a level `Λ = 2^j`, a
centre `ν` and an aperture `0 < c_* ≤ c_fixed`. The data are the classes of `L²(D)` and the integral
of an amplitude uses any Borel representative which is zero off D. Norms of an amplitude are
functions of its pointwise length, which is the norm of a scalar or of the components of a tensor in
an orthonormal frame, and the Hermitian observer length of a covariant tensor.
-/

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Initial.Differentiate (unit unit_apply)
open PhaseSlab (SpectralCap sliceVolume flatVolume slabVolume)

namespace FixedChoices

variable (q : FixedChoices)

/-- The largest aperture `c_fixed = min{1/8,c_F,(4H)⁻¹}`. -/
def aperture : ℝ := min (1/8) (min q.cF (4*q.H)⁻¹)

theorem aperture_mem : q.aperture ∈ Ioc (0:ℝ) (1/8) :=
  ⟨lt_min (by norm_num) (lt_min q.cF_mem.1 (inv_pos.mpr
    (mul_pos four_pos (FixedInput.H_pos q)))),min_le_left _ _⟩

end FixedChoices

/-- Definition `st:fd136-4:fixed-data`. An input with an unweighted fixed cap. -/
structure FixedData (q : FixedChoices) (S η : ℝ) extends FixedInput q S η where
  j : ℕ
  ν : Sphere
  cs : ℝ
  cs_mem : cs ∈ Ioc 0 q.aperture

namespace FixedData

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η)

theorem cs_le : D.cs ≤ 1/8 ∧ D.cs ≤ q.cF ∧ D.cs * (4*q.H) ≤ 1 := by
  have h := D.cs_mem.2
  have hH := mul_pos four_pos (FixedInput.H_pos q)
  refine ⟨h.trans (min_le_left _ _),h.trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  exact (le_div_iff₀ hH).mp ((h.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
    (one_div _).symm)

/-- The cap with the frequency `Λ = 2^j`, the aperture `c_*` and the centre `ν`. -/
def spectral : SpectralCap where
  Λ := 2^D.j
  c := D.cs
  ν := D.ν
  one_le := one_le_pow₀ one_le_two
  pos := D.cs_mem.1
  le_half := D.cs_le.1.trans (by norm_num)

/-- The radius `δ = c_*Λ^{-1/2}`. -/
abbrev δ : ℝ := D.spectral.δ

/-- The closed cap `B_ν = {ω : |ω-ν| ≤ δ}`. -/
abbrev cap : Set Sphere := D.spectral.cap

/-- The spectral set `D = {ξ ∈ 𝒜_Λ : ξ/|ξ| ∈ B_ν}`. -/
abbrev sector : Set Space := D.spectral.spectrum

/-- The unweighted data, the classes in `L²(D,dξ)`. -/
abbrev Data : Type := D.spectral.data

theorem δ_eq : D.δ = D.cs * (2^D.j : ℝ) ^ (-(1:ℝ)/2) := rfl

theorem mem_cap {θ : Sphere} : θ ∈ D.cap ↔ ‖(θ : Space) - D.ν‖ ≤ D.δ := by
  rw [cap,D.spectral.cap_eq,Metric.mem_closedBall,Subtype.dist_eq,dist_eq_norm]
  rfl

theorem mem_sector {ξ : Space} :
    ξ ∈ D.sector ↔ ξ ∈ Aggregation.Spectral.annulus (2^D.j) ∧ unit ξ ∈ D.cap := by
  have hΛ := D.spectral.Λ_pos
  have key {ξ : Space} (hξ : ξ ≠ 0) : ξ ∈ D.sector ↔
      ‖ξ‖ ∈ Icc (D.spectral.Λ/2) (2*D.spectral.Λ) ∧ unit ξ ∈ D.cap := by
    have h1 : ξ = ‖ξ‖ • (unit ξ : Space) := by
      rw [unit_apply hξ,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),one_smul]
    conv_lhs => rw [h1]
    exact D.spectral.ray_mem (norm_pos_iff.mpr hξ) (unit ξ)
  by_cases hξ : ξ = 0
  · subst hξ
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨z,hz,he⟩ := h
      have h2 : ‖z.1 • (z.2 : Space)‖ = 0 := norm_eq_zero.mpr he
      rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_eq_zero] at h2
      exact absurd (h2 ▸ hz.1.1) (by linarith)
    · have h2 : (2:ℝ)^D.j/2 ≤ ‖(0:Space)‖ := h.1.1
      rw [norm_zero] at h2
      exact absurd h2 (not_le.mpr (half_pos hΛ))
  · exact key hξ

/-- An amplitude with values in a fixed finite-dimensional fibre, for instance the scalars, the
complex covariant tensors on spacetime vectors or arrays of components. It is jointly Borel on the
slab times the cap and bounded in the angle at every point of the slab. -/
structure Amplitude {V : Type*} [NormedAddCommGroup V] (G : ℝ × Space → Sphere → V) : Prop where
  borel : StronglyMeasurable fun z : ↥(Icc (0:ℝ) S ×ˢ (univ : Set Space)) × D.cap => G z.1 z.2
  bounded : ∀ p ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space), ∃ C, ∀ θ ∈ D.cap, ‖G p θ‖ ≤ C

/-- The integral `A_G g(t,x) = ∫_D e^{iλu_ω(t,x)} G_ω(t,x) g(ξ) dξ`. -/
def op {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ℝ × Space → Sphere → V)
    (g : D.Data) (p : ℝ × Space) : V :=
  D.spectral.operator (fun θ => D.u (p.1,p.2,θ)) (G p) g

/-- A Borel representative which is zero off D is a datum on D with the same norm. -/
theorem representative {g : D.Data} {f : Space → ℂ} (H : D.spectral.Represents g f) :
    Aggregation.Spectral.Datum D.sector f ∧ eLpNorm f 2 volume = ‖g‖ₑ :=
  ⟨⟨H.borel,H.off,H.memLp⟩,H.norm⟩

/-- The integral `A_G g` is absolutely convergent and is computed with any Borel representative of g
which is zero off D. Only the values of G on the cap enter. -/
theorem op_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {G : ℝ × Space → Sphere → V} (hG : D.Amplitude G) {g : D.Data} {f : Space → ℂ}
    (H : D.spectral.Represents g f) {p : ℝ × Space}
    (hp : p ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space)) :
    IntegrableOn (fun ξ => (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) •
      G p (unit ξ)) D.sector ∧
    D.op G g p = ∫ ξ in D.sector,
      (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) • G p (unit ξ) := by
  obtain ⟨C,hC⟩ := hG.bounded p hp
  let φ : Sphere → ℝ := fun θ => D.u (p.1,p.2,θ)
  let a : Sphere → V := Function.extend Subtype.val (fun θ : D.cap => G p θ) 0
  have hc : MeasurableSet D.cap := D.spectral.cap_measurable
  have hs : MeasurableSet D.sector := D.spectral.spectrum_measurable
  have h1 : StronglyMeasurable fun θ : D.cap => G p θ :=
    hG.borel.comp_measurable (measurable_const.prodMk measurable_id : Measurable fun θ : D.cap =>
      ((⟨p,hp⟩ : ↥(Icc (0:ℝ) S ×ˢ (univ : Set Space))),θ))
  have ha : StronglyMeasurable a :=
    (MeasurableEmbedding.subtype_coe hc).stronglyMeasurable_extend h1 stronglyMeasurable_zero
  have h2 {θ : Sphere} (hθ : θ ∈ D.cap) : a θ = G p θ :=
    Subtype.val_injective.extend_apply (fun θ : D.cap => G p θ) 0 ⟨θ,hθ⟩
  have h3 (θ : Sphere) : ‖a θ‖ ≤ |C| := by
    by_cases hθ : θ ∈ D.cap
    · rw [h2 hθ]
      exact (hC θ hθ).trans (le_abs_self C)
    · have h4 : a θ = 0 := Function.extend_apply' _ _ _ fun ⟨x,hx⟩ => hθ (hx ▸ x.2)
      rw [h4,norm_zero]
      exact abs_nonneg C
  have hφ : Measurable φ := (PhaseSlab.phase_borel D.phase).of_uncurry_left
    (x := (⟨p,hp⟩ : ↥(PhaseSlab.space (Time.Domain.closedInterval D.pos) Space)))
  have d := (D.representative H).1
  have h5 : Aggregation.Spectral.integrand φ a f = D.sector.indicator fun ξ =>
      (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) • G p (unit ξ) := by
    funext ξ
    by_cases hξ : ξ ∈ D.sector
    · have h6 : ξ ≠ 0 := fun h => (Aggregation.Spectral.cap_support D.spectral).origin (h ▸ hξ)
      rw [indicator_of_mem hξ,Aggregation.Spectral.integrand_apply _ _ _ h6,
        h2 (D.mem_sector.mp hξ).2]
    · rw [indicator_of_notMem hξ]
      by_cases h6 : ξ = 0
      · rw [h6,Aggregation.Spectral.integrand_origin]
      · rw [Aggregation.Spectral.integrand_apply _ _ _ h6,H.off ξ hξ,mul_zero,zero_smul]
  have h6 := d.integrand_integrable (Aggregation.Spectral.cap_support D.spectral) hφ ha h3
  rw [h5] at h6
  refine ⟨(integrable_indicator_iff hs).mp h6,?_⟩
  have h7 : D.op G g p = D.spectral.integral φ a f := by
    rw [op,H.operator_eq]
    exact setIntegral_congr_fun hc fun θ hθ => by simp only [h2 hθ,φ]
  rw [h7,← Aggregation.Spectral.synthesis_cap D.spectral d hφ ha fun θ _ => h3 θ,
    Aggregation.Spectral.synthesis,h5,integral_indicator hs]

/-! ### Norms -/

/-- The slice norm `‖·‖_{2,t}` of a field of length `F`. -/
def sliceNorm (t : ℝ) (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun x => F (t,x)) 2 (sliceVolume D.slab t)

/-- The norm in `L²(dV₀)` with `dV₀ = dt dμ_t` of a field of length `F`. -/
def flatNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := eLpNorm F 2 (flatVolume D.slab)

/-- The norm in `L²(dV)` with `dV = n dV₀` of a field of length `F`. -/
def bulkNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := eLpNorm F 2 (slabVolume D.slab)

/-- `‖G‖_∞`, the supremum over the slab times the cap of the length `F` of an amplitude. -/
def supNorm (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ p ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space), ⨆ θ ∈ D.cap, F p θ

/-- `‖G‖_face`, the supremum of the `L²(dt dA_t)` norms over the own faces. -/
def faceNorm (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ ∈ D.cap, D.toOpticalSlab.ownNorm 2 θ fun p => F p θ

/-- `‖G‖_sec`, the supremum of the `L²(dA_t)` norms over the own sections. -/
def sectionNorm (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ ∈ D.cap, D.toOpticalSlab.secNorm 2 θ fun p => F p θ

/-! ### The normalized normal increment -/

/-- `w_ω = Λ^{1/2}(N_ω - N_ν)`. -/
def w (p : ℝ × Space) (θ : Sphere) : Space := √(2^D.j) • (D.N p θ - D.N p D.ν)

/-- The components of a slice vector in the orthonormal frame `(E_i)`. -/
def components (p : ℝ × Space) (v : Space) : Space :=
  WithLp.toLp 2 fun i => D.slab.slice p v (D.frame.E i p)

/-- The square sum of the components in the frame is the length of a slice vector. -/
theorem components_norm {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (v : Space) :
    ‖D.components p v‖ = D.slab.length p v := by
  obtain ⟨b,hb,ho⟩ := D.frame.exists_basis_at hp
  rw [EuclideanSpace.norm_eq,NormalSlab.length]
  congr 1
  refine Eq.trans ?_ (ho.squared v).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,← ho.coord v i,hb i]
  rfl

/-- The components of the tensor `G w^{⊗k}` in the frame `(E_i)`. -/
def tensor (k : ℕ) (G : ℝ × Space → Sphere → ℂ) (p : ℝ × Space) (θ : Sphere) :
    PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  TransportCap.power k (D.components p (D.w p θ)) (G p θ)

/-- With `w^{⊗0} = 1` the tensor for `k = 0` is the scalar `G`. -/
theorem tensor_zero (G : ℝ × Space → Sphere → ℂ) (p : ℝ × Space) (θ : Sphere)
    (I : Fin 0 → Fin 3) : D.tensor 0 G p θ I = G p θ := by
  simp [tensor,TransportCap.power]

/-- The Hermitian length of `G w^{⊗k}` is `|w|^k |G|`. -/
theorem tensor_norm (k : ℕ) (G : ℝ × Space → Sphere → ℂ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
    (θ : Sphere) : ‖D.tensor k G p θ‖ = D.slab.length p (D.w p θ) ^ k * ‖G p θ‖ := by
  rw [tensor,TransportCap.power_norm,D.components_norm hp]

end FixedData
end Curvature.Optical.Buffer
