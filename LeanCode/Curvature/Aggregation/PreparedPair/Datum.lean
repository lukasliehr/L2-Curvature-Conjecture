import Curvature.Aggregation.AngularProducts.Pair
import Curvature.Optical.HessianProjection.NullCurrents

/-!
# The prepared pair of the first adjoint

Definition `st:fd144-2:pair`. A datum consists of a signed prefix with the ordinary faces and the
fields (3) and (4), all for one split of the shear, one interval of labels and constants fixed
before the prefix, and of a choice of `p`, `j`, `Ω`, `h₀` with an ordered pair `(ν,ν')` of separated
centres of `Γ(Ω)`. The opposite order is a datum with the same prefix. For a multiplier `A` the
numbers `I[A]` and `I_t[A]` are the Bochner integrals of
`e^{iΦ} A η_ν(ω) η_ν'(ω') h₀(ξ) conj (h₀(ξ'))`
for the product of `dV` or `dμ_t` with the restricted Lebesgue measures of the two closed annular
caps. They depend only on the values of `A` over the closed slab and these caps. For a formula `Z`
in the datum, `𝔖Z` is the sum of the real parts of its values in the two orders.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ComplexConjugate
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (NormalPair pairDensity pairWeight polarMeasure rayPoint)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- **Definition** `st:fd144-2:pair`. The prefix choices `C` and the numerical bounds `κ` are fixed
before the datum. The field contains the ordinary faces, the section field and the individual and
pair requirements on the same representatives, with one split `X^o, Y^o` of the trace-free shear and
one bounded closed interval `[lo,hi]` of labels. The pair contains `p`, `j`, the macrocap, the
spectral datum `h₀` and the ordered separated centres. -/
structure PairDatum (C : PrefixChoices p) (κ : ProductConstants) where
  S : ℝ
  η : ℝ
  X : SignedPrefix C S η
  Xo : Event → Sphere → Tensor Space 0 2
  Yo : Event → Sphere → Tensor Space 0 2
  lo : ℝ
  hi : ℝ
  field : ProductField κ X Xo Yo lo hi
  pair : PairChoice X

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### The two orders and the sizes -/

/-- The datum in the opposite order `(ν',ν)`, with the same prefix and the same fields. -/
def swap : PairDatum C κ where
  S := d.S
  η := d.η
  X := d.X
  Xo := d.Xo
  Yo := d.Yo
  lo := d.lo
  hi := d.hi
  field := d.field
  pair := d.pair.swap

theorem swap_swap : d.swap.swap = d := by
  obtain ⟨S,η,X,Xo,Yo,lo,hi,h,o⟩ := d
  simp only [swap,PairChoice.swap_swap]

/-- The increasing phase, the same in both slots. -/
abbrev phase : SpherePhase d.X.datum.slab := d.X.phase

/-- The frequency `Λ = 2^j`. -/
def Λ : ℝ := (2:ℝ) ^ d.pair.j

/-- The distance `θ = |ν-ν'|` of the centres. -/
def gap : ℝ := ‖(d.pair.ν 0 : Space) - d.pair.ν 1‖

/-- The scaled distance `r = √Λ θ`. -/
def r : ℝ := √d.Λ * d.gap

/-- The cap weights `η_ν` and `η_ν'`. -/
def weight (m : Fin 2) : Sphere → ℝ := (d.X.system d.pair.j).η (d.pair.ν m)

/-- The closed caps `B_ν` and `B_ν'` of directions. -/
def cap (m : Fin 2) : Set Sphere := (d.X.system d.pair.j).B (d.pair.ν m)

/-- The masses `γ_ν` and `γ_ν'` of `h₀`. -/
def γ (m : Fin 2) : ℝ := (d.X.system d.pair.j).γ d.pair.h (d.pair.ν m)

/-- The size `e = η(1/64)^p` of the scalar. -/
def e : ℝ := d.X.e d.pair.r

/-- The size `E = e²γ_νγ_ν'` of the pair. -/
def E : ℝ := d.e ^ 2 * (d.γ 0 * d.γ 1)

/-- The scalar `f = χ₀τ(b-1)^p` of the prefix. -/
def f (q : Event) (θ : Sphere) : ℝ := d.X.f d.pair.r q θ

/-- The product `𝒜_ν × 𝒜_ν'` of the two closed annular caps. -/
def caps : Set (Space × Space) := d.pair.annularCap 0 ×ˢ d.pair.annularCap 1

/-- The scalar, geometric and normal records of the ordered pair. -/
def record : NormalPair κ.toNormalConstants d.X.charted := d.field.pair d.pair

/-- The two orders have the same prefix, fields and sizes. The centres, weights, caps and masses are
exchanged. -/
theorem swap_eq : (d.swap.S = d.S ∧ d.swap.η = d.η ∧ d.swap.lo = d.lo ∧ d.swap.hi = d.hi) ∧
    (d.swap.Λ = d.Λ ∧ d.swap.gap = d.gap ∧ d.swap.r = d.r ∧ d.swap.e = d.e ∧ d.swap.E = d.E) ∧
    (∀ q θ, d.swap.f q θ = d.f q θ) ∧ d.swap.record = d.record.swap ∧
    (∀ z, z ∈ d.swap.caps ↔ z.swap ∈ d.caps) ∧
    ∀ m : Fin 2, d.swap.pair.ν m = d.pair.ν m.rev ∧ d.swap.weight m = d.weight m.rev ∧
      d.swap.cap m = d.cap m.rev ∧ d.swap.γ m = d.γ m.rev := by
  have hg : d.swap.gap = d.gap := norm_sub_rev _ _
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,hg,congrArg (√d.Λ * ·) hg,rfl,?_⟩,fun _ _ => rfl,rfl,
    fun z => and_comm,fun m => ⟨rfl,rfl,rfl,rfl⟩⟩
  exact congrArg (d.e ^ 2 * ·) (mul_comm _ _)

/-- The records of the pair use the centres, the weights, the closed caps, the masses, the datum
and the sizes of the definition. -/
theorem record_eq : (∀ m, d.record.ν m = d.pair.ν m ∧ d.record.η m = d.weight m ∧
      d.record.B m = d.cap m ∧ d.record.γ m = d.γ m) ∧
    d.record.spectral.v = d.pair.h ∧ d.record.spectral.Λ = d.Λ ∧ d.record.gap = d.gap ∧
    d.record.r = d.r ∧ d.record.symbol.e = d.e ∧ d.record.E = d.E ∧
    ∀ q θ, d.record.symbol.f q θ = d.f q θ := by
  have h (m : Fin 2) := d.field.pair_spec d.pair m
  have hγ (m : Fin 2) : d.record.γ m = d.γ m := (h m ((0:ℝ),0) (d.pair.ν 0)).2.2.2.1
  refine ⟨fun m => ⟨rfl,rfl,(h m ((0:ℝ),0) (d.pair.ν 0)).2.2.1,hγ m⟩,rfl,rfl,rfl,rfl,rfl,?_,
    fun _ _ => rfl⟩
  exact congrArg₂ (fun a b => d.e ^ 2 * (a * b)) (hγ 0) (hγ 1)

/-- The clauses of the definition on the prefix and the pair. The time interval has length at most
one and `0 < η ≤ 1/64`. The faces, the fields (3) and (4), the split and the interval of labels with
its length bound are common to both slots, with the constants `K_ch ≤ A`. The function `h₀` is
Borel, square integrable and zero off the annulus `Λ/2 ≤ |ξ| ≤ 2Λ` and off the directions of `Ω`.
The centres are distinct and belong to `Γ(Ω)`, with `r ≥ r_* ≥ 1`. -/
theorem spec : (0 < d.S ∧ d.S ≤ 1 ∧ d.η ∈ Ioc (0:ℝ) (1/64)) ∧
    (d.X.FaceInput κ.Kf κ.Raff ∧ SectionField d.X κ.Kf κ.K κ.A ∧ 1 ≤ κ.K ∧ κ.K ≤ κ.A) ∧
    (d.X.LabelInterval d.lo d.hi ∧ d.hi - d.lo ≤ κ.ℓ) ∧
    (∀ m, CapBounds κ d.field.interval d.field.compared d.field.cutoff d.Xo d.Yo
      (d.pair.cap m)) ∧
    (Measurable d.pair.h ∧ MemLp d.pair.h 2 ∧ ∀ ξ, ξ ∉ Spectral.annulus d.Λ ∨
      unit ξ ∉ (d.X.system d.pair.j).Ω d.pair.k → d.pair.h ξ = 0) ∧
    (∀ m, d.pair.ν m ∈ (d.X.system d.pair.j).centres ((d.X.system d.pair.j).Ω d.pair.k)) ∧
    d.pair.ν 0 ≠ d.pair.ν 1 ∧ 1 ≤ C.caps.r ∧ C.caps.r ≤ d.r ∧ 0 < d.gap ∧ 1 ≤ d.Λ := by
  refine ⟨⟨d.X.datum.pos,d.X.datum.le_one,d.X.size⟩,
    ⟨d.field.face,d.field.single,κ.one_le_K,κ.K_le_A⟩,⟨d.field.interval,d.field.length⟩,
    fun m => d.field.caps _,⟨d.pair.datum.borel,d.pair.datum.square,fun ξ hξ => ?_⟩,
    fun m => (d.pair.cap m).mem,d.pair.separated.1,C.caps.one_le_r,d.pair.separated.2,
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => d.pair.separated.1 (Subtype.ext h)),
    one_le_pow₀ one_le_two⟩
  exact d.pair.datum.off ξ fun h => hξ.elim (fun h' => h' h.1) fun h' => h' h.2

/-- The sizes are positive or nonnegative. -/
theorem sizes : 0 < d.Λ ∧ 0 < d.r ∧ 0 < d.e ∧ (∀ m, 0 ≤ d.γ m) ∧ 0 ≤ d.E := by
  have hγ (m : Fin 2) : 0 ≤ d.γ m := by
    rw [← (d.record_eq.1 m).2.2.2]
    exact Real.sqrt_nonneg _
  obtain ⟨-,-,-,-,-,-,-,h₁,h₂,-,h₃⟩ := d.spec
  exact ⟨zero_lt_one.trans_le h₃,zero_lt_one.trans_le (h₁.trans h₂),d.X.e_pos _,hγ,
    mul_nonneg (sq_nonneg _) (mul_nonneg (hγ 0) (hγ 1))⟩

/-- The own norm of a cap is the supremum over its angles and all levels of the norms for
`dt dA_t` on the faces `H_{z,ω}`. -/
theorem own_eq {W : Type*} [NormedAddCommGroup W] (m : Fin 2) (s : ℝ≥0∞)
    (F : Event → Sphere → W) : d.X.charted.own (d.cap m) s F =
      ⨆ ω ∈ d.cap m, ⨆ z, eLpNorm (fun q => F q ω) s (d.X.faceMeasure z ω) := rfl

/-! ### The coefficients on the closed caps -/

/-- The coefficients `s = g_t(N,N')`, `q = s-1`, `h = 1-s²`, `U = N - sN'`,
`Φ = λu_ω - λ'u_ω'` and `c₊ = ia/(λ'q)`. The second slot has its own angle. -/
theorem coefficients (q : Event) (ω ω' : Sphere) (l l' : ℝ) :
    Canonical.s d.phase q ω ω' = d.X.datum.slab.slice q (d.X.N q ω) (d.X.N q ω') ∧
    Canonical.q d.phase q ω ω' = Canonical.s d.phase q ω ω' - 1 ∧
    Canonical.sinSq d.phase q ω ω' = 1 - Canonical.s d.phase q ω ω' ^ 2 ∧
    Canonical.U d.phase q ω ω' = d.X.N q ω - Canonical.s d.phase q ω ω' • d.X.N q ω' ∧
    Canonical.Φ d.phase q ω ω' l l' = l * d.phase.phase ω q - l' * d.phase.phase ω' q ∧
    Canonical.cPlus d.phase q ω ω' l' = Complex.I * ((d.X.b q ω)⁻¹ : ℝ) /
      ((l' * Canonical.q d.phase q ω ω' : ℝ) : ℂ) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Over the closed slab and the two closed annular caps the frequencies do not vanish, their
directions belong to the closed caps, and `q < 0 < h`. -/
theorem across {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
    (‖z.1‖ ∈ Icc (d.Λ / 2) (2 * d.Λ) ∧ ‖z.2‖ ∈ Icc (d.Λ / 2) (2 * d.Λ)) ∧
    (0 < ‖z.1‖ ∧ 0 < ‖z.2‖) ∧ (unit z.1 ∈ d.cap 0 ∧ unit z.2 ∈ d.cap 1) ∧
    0 ≤ Canonical.s d.phase q (unit z.1) (unit z.2) ∧
    Canonical.q d.phase q (unit z.1) (unit z.2) < 0 ∧
    0 < Canonical.sinSq d.phase q (unit z.1) (unit z.2) := by
  have h₁ : ‖z.1‖ ∈ Icc (d.Λ / 2) (2 * d.Λ) := ⟨hz.1.1.1,hz.1.1.2⟩
  have h₂ : ‖z.2‖ ∈ Icc (d.Λ / 2) (2 * d.Λ) := ⟨hz.2.1.1,hz.2.1.2⟩
  have h₃ : 0 < d.Λ / 2 := half_pos d.sizes.1
  have h₄ : unit z.1 ∈ d.record.B 0 := (d.record_eq.1 0).2.2.1.symm ▸ hz.1.2
  have h₅ : unit z.2 ∈ d.record.B 1 := (d.record_eq.1 1).2.2.1.symm ▸ hz.2.2
  have h₆ := d.record.across_caps hq h₄ h₅
  exact ⟨⟨h₁,h₂⟩,⟨h₃.trans_le h₁.1,h₃.trans_le h₂.1⟩,⟨hz.1.2,hz.2.2⟩,
    d.record.sign q hq _ h₄ _ h₅,h₆.2.2.1,h₆.2.2.2.1⟩

/-! ### The integrals -/

section Integrals

variable {μ : Measure Event} {B B' : Event → Space × Space → ℂ}

/-- The product of the restricted Lebesgue measures `dξ`, `dξ'` on the two closed annular caps. -/
def frequencies : Measure (Space × Space) :=
  (volume.restrict (d.pair.annularCap 0)).prod (volume.restrict (d.pair.annularCap 1))

instance : SFinite d.frequencies := by
  unfold frequencies
  infer_instance

/-- The integrand `e^{iΦ} A η_ν(ω) η_ν'(ω') h₀(ξ) conj (h₀(ξ'))`. -/
def density (B : Event → Space × Space → ℂ) (q : Event) (z : Space × Space) : ℂ :=
  pairDensity d.phase (d.weight 0) (d.weight 1) d.pair.h B q z

/-- The absolute density of the multiplier is integrable for the product of `μ` with the measure of
the two annular caps. -/
def Admissible (μ : Measure Event) (B : Event → Space × Space → ℂ) : Prop :=
  Integrable (fun w : Event × (Space × Space) => d.density B w.1 w.2) (μ.prod d.frequencies)

/-- The integral `I[A]` over the slab, for `dV = n dt dμ_t`. -/
def I (B : Event → Space × Space → ℂ) : ℂ := d.pair.pairing d.X.dV B

/-- The integral `I_t[A]` over the slice `Σ_t`, for `dμ_t`. -/
def It (t : ℝ) (B : Event → Space × Space → ℂ) : ℂ :=
  d.pair.pairing (PairChoice.timeFace d.X t) B

theorem density_eq (q : Event) (z : Space × Space) : d.density B q z =
    Complex.exp (Complex.I * ↑(‖z.1‖ * d.phase.phase (unit z.1) q -
      ‖z.2‖ * d.phase.phase (unit z.2) q)) * B q z * (d.weight 0 (unit z.1) : ℂ) *
        (d.weight 1 (unit z.2) : ℂ) * d.pair.h z.1 * conj (d.pair.h z.2) := by
  simp only [density,pairDensity,pairWeight,Canonical.Φ]
  push_cast
  ring

/-- The weight of the pair vanishes off the product of the closed annular caps. -/
theorem weight_off {z : Space × Space} (hz : z ∉ d.caps) :
    pairWeight (d.weight 0) (d.weight 1) d.pair.h z = 0 := by
  have hw (m : Fin 2) (ξ : Space) (hξ : ξ ∉ d.pair.annularCap m) :
      d.pair.h ξ = 0 ∨ d.weight m (unit ξ) = 0 := by
    by_contra! hn
    refine hξ ⟨?_,by_contra fun h₁ =>
      hn.2 ((d.X.system d.pair.j).η_off (d.pair.cap m).centre h₁)⟩
    exact (by_contra fun h₁ => hn.1 (d.pair.datum.off ξ fun h₂ => h₁ h₂) :
      ξ ∈ (d.X.system d.pair.j).cell ((d.X.system d.pair.j).Ω d.pair.k)).1
  rcases not_and_or.mp hz with h | h
  · rcases hw 0 z.1 h with h₁ | h₁ <;> simp [pairWeight,h₁]
  · rcases hw 1 z.2 h with h₁ | h₁ <;> simp [pairWeight,h₁]

theorem density_off (q : Event) {z : Space × Space} (hz : z ∉ d.caps) : d.density B q z = 0 := by
  rw [density,pairDensity,d.weight_off hz,zero_mul,mul_zero]

theorem frequencies_eq : d.frequencies = volume.restrict d.caps :=
  Measure.prod_restrict _ _

/-- The volumes of the slab and of the slices are s-finite measures on the closed slab. -/
theorem physical : (SFinite d.X.dV ∧ ∀ᵐ q ∂d.X.dV, q.1 ∈ Icc 0 d.S) ∧ ∀ t ∈ Icc 0 d.S,
    SFinite (PairChoice.timeFace d.X t) ∧
      ∀ᵐ q ∂PairChoice.timeFace d.X t, q.1 ∈ Icc 0 d.S := by
  obtain ⟨h₁,h₂,h₃⟩ := d.X.charted.physical_measures
  exact ⟨⟨h₁,h₂⟩,h₃⟩

variable {d}

/-- The integrability may be tested with all frequencies. -/
theorem admissible_iff [SFinite μ] : d.Admissible μ B ↔ Integrable
    (fun w : Event × (Space × Space) => d.density B w.1 w.2) (μ.prod volume) := by
  have h : μ.prod d.frequencies = (μ.prod volume).restrict (univ ×ˢ d.caps) := by
    rw [frequencies_eq,← Measure.prod_restrict,Measure.restrict_univ]
  rw [Admissible,h]
  refine integrableOn_iff_integrable_of_support_subset fun w hw => ⟨mem_univ _,?_⟩
  exact by_contra fun h => hw (d.density_off w.1 h)

/-- For a multiplier which is measurable on the product, the density is integrable as soon as the
integral of its absolute value is finite. -/
theorem admissible_of_measurable [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 d.S)
    (hB : AEStronglyMeasurable (fun w : Event × (Space × Space) => B w.1 w.2) (μ.prod volume))
    (h : ∫⁻ w : Event × (Space × Space), ‖d.density B w.1 w.2‖ₑ ∂μ.prod volume < ⊤) :
    d.Admissible μ B := by
  have hw : Measurable (pairWeight (d.weight 0) (d.weight 1) d.pair.h) := by
    have h₁ (m : Fin 2) : Measurable (d.weight m) :=
      (d.X.system d.pair.j).borel _ (d.pair.cap m).centre
    have hu := Initial.Differentiate.unit_measurable
    exact (Complex.measurable_ofReal.comp (((h₁ 0).comp (hu.comp measurable_fst)).mul
      ((h₁ 1).comp (hu.comp measurable_snd)))).mul ((d.pair.datum.borel.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (d.pair.datum.borel.comp measurable_snd)))
  exact admissible_iff.mpr ⟨(CapInputs.phase_factor_measurable hμ).mul
    ((hw.comp measurable_snd).aestronglyMeasurable.mul hB),h⟩

/-- The iterated integral is the Bochner integral over the product measure. -/
theorem pairing_integral [SFinite μ] (h : d.Admissible μ B) : d.pair.pairing μ B =
    ∫ w : Event × (Space × Space), d.density B w.1 w.2 ∂μ.prod d.frequencies :=
  (d.pair.pairing_eq μ B).trans (integral_prod _ h).symm

/-- `I[A]` is the Bochner integral of the density over the slab times the two annular caps. -/
theorem I_eq (h : d.Admissible d.X.dV B) :
    d.I B = ∫ w : Event × (Space × Space), d.density B w.1 w.2 ∂d.X.dV.prod d.frequencies :=
  haveI := d.physical.1.1
  pairing_integral h

/-- `I_t[A]` is the Bochner integral of the density over the slice times the two annular caps. -/
theorem It_eq {t : ℝ} : (d.Admissible (PairChoice.timeFace d.X t) B ↔
      Integrable (fun w : Space × (Space × Space) => d.density B (t,w.1) w.2)
        ((d.X.sliceMeasure t).prod d.frequencies)) ∧
    (d.Admissible (PairChoice.timeFace d.X t) B → d.It t B =
      ∫ w : Space × (Space × Space), d.density B (t,w.1) w.2
        ∂(d.X.sliceMeasure t).prod d.frequencies) := by
  haveI : SFinite (d.X.sliceMeasure t) :=
    haveI := (PhaseSlab.sliceVolume_properties d.X.datum.slab t).2.2
    inferInstanceAs (SFinite (PhaseSlab.sliceVolume d.X.datum.slab t))
  have he : MeasurableEmbedding (Prod.map (Prod.mk t : Space → Event)
      (id : Space × Space → Space × Space)) :=
    (MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id).prodMap .id
  have hm : (PairChoice.timeFace d.X t).prod d.frequencies =
      ((d.X.sliceMeasure t).prod d.frequencies).map (Prod.map (Prod.mk t) id) := by
    rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id,Measure.map_id]
    rfl
  haveI : SFinite (PairChoice.timeFace d.X t) := by unfold PairChoice.timeFace; infer_instance
  refine ⟨?_,fun h => ?_⟩
  · rw [Admissible,hm,he.integrable_map_iff]
    rfl
  · rw [It,pairing_integral h,hm,he.integral_map]
    rfl

/-- In polar coordinates `ξ = λω`, `ξ' = λ'ω'` both slots have the measure `λ² dλ dω` with the round
measure of the sphere. -/
theorem pairing_polar [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 d.S) (h : d.Admissible μ B) :
    d.pair.pairing μ B = ∫ q, ∫ w : (ℝ × Sphere) × (ℝ × Sphere),
      Complex.exp (Complex.I * ↑(w.1.1 * d.phase.phase w.1.2 q - w.2.1 * d.phase.phase w.2.2 q)) *
        (((d.weight 0 w.1.2 * d.weight 1 w.2.2 : ℝ) : ℂ) *
          (d.pair.h (rayPoint w.1) * conj (d.pair.h (rayPoint w.2))) *
            B q (rayPoint w.1,rayPoint w.2)) ∂(polarMeasure.prod polarMeasure) ∂μ := by
  have h₁ := admissible_iff.mp h
  have h₂ : Integrable (fun w : Event × (Space × Space) =>
      pairWeight (d.weight 0) (d.weight 1) d.pair.h w.2 * B w.1 w.2) (μ.prod volume) := by
    have hp := CapInputs.phase_factor_measurable (P := d.phase) hμ
    refine ((hp.star.mul h₁.1).congr (.of_forall fun w => ?_) |> fun hm =>
      h₁.mono hm (.of_forall fun w => (CapInputs.pairDensity_norm w.1 w.2).ge))
    have he (x : ℝ) : conj (Complex.exp (Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := by
      rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
      simp
    change conj (Complex.exp _) * (Complex.exp _ * _) = _
    rw [← mul_assoc,he,one_mul]
  exact CapInputs.pairing_polar hμ h₂

/-! ### Rules for the integrals -/

/-- The integrals depend only on the values over the closed slab and the two closed annular
caps. -/
theorem pairing_congr (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 d.S)
    (h : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps, B q z = B' q z) :
    d.pair.pairing μ B = d.pair.pairing μ B' :=
  CapInputs.pairing_congr (hμ.mono fun q hq z hz =>
    h q hq z (by_contra fun h' => hz (d.weight_off h')))

theorem I_congr (h : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps, B q z = B' q z) :
    d.I B = d.I B' := pairing_congr d.physical.1.2 h

theorem It_congr {t : ℝ} (h : ∀ x : Space, ∀ z ∈ d.caps, B (t,x) z = B' (t,x) z) :
    d.It t B = d.It t B' := by
  have h₁ : ∀ᵐ q ∂PairChoice.timeFace d.X t, q.1 = t :=
    (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurable_fst (measurableSet_singleton t))).mpr (.of_forall fun _ => rfl)
  refine CapInputs.pairing_congr (h₁.mono fun q hq z hz => ?_)
  obtain ⟨t',x⟩ := q
  obtain rfl : t' = t := hq
  exact h x z (by_contra fun h' => hz (d.weight_off h'))

theorem Admissible.congr (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 d.S) [SFinite μ] (hB : d.Admissible μ B)
    (h : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps, B q z = B' q z) : d.Admissible μ B' := by
  refine admissible_iff.mpr ((admissible_iff.mp hB).congr ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with w hw
  by_cases hz : w.2 ∈ d.caps
  · simp only [density,pairDensity,h w.1 hw w.2 hz]
  · rw [d.density_off w.1 hz,d.density_off w.1 hz]

theorem Admissible.add (h : d.Admissible μ B) (h' : d.Admissible μ B') :
    d.Admissible μ fun q z => B q z + B' q z :=
  (Integrable.add h h').congr (.of_forall fun w => by
    simp only [density,pairDensity,Pi.add_apply]
    ring)

theorem Admissible.smul (a : ℂ) (h : d.Admissible μ B) : d.Admissible μ fun q z => a * B q z :=
  (Integrable.const_mul h a).congr (.of_forall fun w => by
    simp only [density,pairDensity]
    ring)

theorem pairing_add [SFinite μ] (h : d.Admissible μ B) (h' : d.Admissible μ B') :
    d.pair.pairing μ (fun q z => B q z + B' q z) =
      d.pair.pairing μ B + d.pair.pairing μ B' := by
  rw [pairing_integral h,pairing_integral h',pairing_integral (h.add h'),← integral_add h h']
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [density,pairDensity]
  ring

theorem I_add (h : d.Admissible d.X.dV B) (h' : d.Admissible d.X.dV B') :
    d.I (fun q z => B q z + B' q z) = d.I B + d.I B' :=
  haveI := d.physical.1.1
  pairing_add h h'

theorem It_add {t : ℝ} (ht : t ∈ Icc 0 d.S) (h : d.Admissible (PairChoice.timeFace d.X t) B)
    (h' : d.Admissible (PairChoice.timeFace d.X t) B') :
    d.It t (fun q z => B q z + B' q z) = d.It t B + d.It t B' :=
  haveI := (d.physical.2 t ht).1
  pairing_add h h'

theorem I_smul (a : ℂ) : d.I (fun q z => a * B q z) = a * d.I B := CapInputs.pairing_smul a

theorem It_smul (t : ℝ) (a : ℂ) : d.It t (fun q z => a * B q z) = a * d.It t B :=
  CapInputs.pairing_smul a

/-- In the opposite order the integrals are the conjugates of the ones with the conjugate multiplier
and the frequencies exchanged. -/
theorem I_swap : d.swap.I B = conj (d.I fun q z => conj (B q z.swap)) := by
  refine Eq.trans ?_ (d.pair.pairing_swap d.X.dV fun q z => conj (B q z.swap)).symm
  exact congrArg (d.pair.swap.pairing d.X.dV)
    (funext fun q => funext fun z => (Complex.conj_conj _).symm)

theorem It_swap (t : ℝ) : d.swap.It t B = conj (d.It t fun q z => conj (B q z.swap)) := by
  refine Eq.trans ?_
    (d.pair.pairing_swap (PairChoice.timeFace d.X t) fun q z => conj (B q z.swap)).symm
  exact congrArg (d.pair.swap.pairing (PairChoice.timeFace d.X t))
    (funext fun q => funext fun z => (Complex.conj_conj _).symm)

end Integrals

/-! ### The sum of the two orders -/

section Sum

variable (Z Z' : PairDatum C κ → ℂ)

/-- The sum `𝔖Z` of the real parts of a formula `Z` in the two orders. The whole formula is
evaluated anew in each order. -/
def sym : ℝ := (Z d).re + (Z d.swap).re

/-- The sum of the two orders is the same in both orders, and it is linear over the reals. -/
theorem sym_rules : d.swap.sym Z = d.sym Z ∧
    d.sym (fun d => Z d + Z' d) = d.sym Z + d.sym Z' ∧
    d.sym (fun d => Z d - Z' d) = d.sym Z - d.sym Z' ∧
    d.sym (fun d => -Z d) = -d.sym Z ∧ ∀ a : ℝ, d.sym (fun d => a * Z d) = a * d.sym Z := by
  refine ⟨?_,?_,?_,?_,fun a => ?_⟩
  · rw [sym,sym,swap_swap,add_comm]
  all_goals
    simp only [sym,Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.re_ofReal_mul]
    ring

theorem sym_le : |d.sym Z| ≤ ‖Z d‖ + ‖Z d.swap‖ :=
  (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))

end Sum

end PairDatum
end Curvature.Aggregation
