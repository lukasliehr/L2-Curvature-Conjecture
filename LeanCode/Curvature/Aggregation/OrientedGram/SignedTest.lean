import Curvature.Aggregation.CommonKernel
import Curvature.Aggregation.OrientedGram.AdjointIdentity
import Curvature.Aggregation.PreparedPair.Datum

/-!
# A signed test and its two orders

Definition `st:ff136-1:test`. For numerical choices fixed before the prefix, a test consists of a
signed prefix at a size `0 < η ≤ 1/64` with the ordinary faces and the fields (3) and (4) on the
same objects, of the choices of `p`, `j`, `Ω` and of a class `h₀ ∈ L²(dξ)` supported on
`A_Ω = {ξ ∈ 𝒜_Λ : ξ/|ξ| ∈ Ω}`, and of a Borel representative `h` of `h₀` that is zero at every point
off `A_Ω`. The same increasing-time phase is used in both slots. The finite set `𝒫` of the separated
unordered pairs has the set `𝒟` of both orders. For `o = (ν,ν') ∈ 𝒟` the numbers `r_o`, `E_o`, `W_o`
and the ordered integrals `I_o`, `I_{o,t}` of `st:p1-adjoint:identity` are defined, in particular
`Z_o = I_o[c₊F U(G)]` and `X_o = I_o[C(VF)U(G)]`. An order `o ∈ 𝒟` gives a prepared pair, and the
integrals are those of this pair.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (pairDensity pairSection pairing pairing_slice)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (cutFamily firstRow nullField secondCoefficient secondRow)
open Spectral (Datum Represents annulus classes)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-! ### The prefix and the spectral class -/

/-- A signed prefix with the ordinary faces and the fields (3) and (4), all on the same objects, an
exponent `r`, denoted by `p` in the text, a scale `Λ = 2^j`, a macrocap `Ω` and a class `h₀` in
`L²(dξ)` supported on `A_Ω`. -/
structure PrefixClass (C : PrefixChoices p) (κ : ProductConstants) where
  S : ℝ
  η : ℝ
  X : SignedPrefix C S η
  Xo : Event → Sphere → Tensor Space 0 2
  Yo : Event → Sphere → Tensor Space 0 2
  lo : ℝ
  hi : ℝ
  field : ProductField κ X Xo Yo lo hi
  r : ℕ
  j : ℕ
  k : Fin C.caps.K₀
  h₀ : classes ((X.system j).cell ((X.system j).Ω k))

/-- A signed test: a Borel function `h : ℝ³ → ℂ` in the class `h₀` which is zero off `A_Ω`. -/
structure SignedTest (C : PrefixChoices p) (κ : ProductConstants) extends PrefixClass C κ where
  h : Space → ℂ
  represents : Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val h

namespace PrefixClass

variable (d : PrefixClass C κ)

/-- The cap system at the scale of the class. -/
abbrev system : CapSystem C.caps d.j := d.X.system d.j

/-- The macrocap `Ω`. -/
def Ω : Set Sphere := d.system.Ω d.k

/-- The scale `Λ = 2^j`. -/
def Λ : ℝ := (2:ℝ) ^ d.j

/-- The set `A_Ω` of the frequencies of the annulus with direction in `Ω`. -/
def support : Set Space := d.system.cell d.Ω

/-- `e = ηκ^p` with `κ = 1/64`. -/
def e : ℝ := d.X.e d.r

/-- The weight `η_ν`. -/
def weight (ν : Sphere) : Sphere → ℝ := d.system.η ν

/-- `f = χ₀τ(b-1)^p`. -/
def f (q : Event) (θ : Sphere) : ℝ := d.X.f d.r q θ

/-- The complex symbol of both slots. -/
def F (q : Event) (θ : Sphere) : ℂ := (d.f q θ : ℂ)

/-- `ℰ = e²‖h₀‖²`. -/
def energy : ℝ := d.e ^ 2 * ‖d.h₀.val‖ ^ 2

/-- The finite set `𝒫` of the unordered separated pairs. -/
def pairs : Finset (Sym2 Sphere) := d.system.separatedPairs d.Ω

/-- The finite set `𝒟` of both orders of the pairs in `𝒫`. -/
def orders : Finset (Sphere × Sphere) := d.system.orderedPairs d.Ω

/-- `r_o = √Λ|ν-ν'|`. -/
def radius (o : Sphere × Sphere) : ℝ := √d.Λ * ‖(o.1 : Space) - o.2‖

theorem mem_support {ξ : Space} : ξ ∈ d.support ↔ (d.Λ / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * d.Λ) ∧
    ∃ θ ∈ d.Ω, (θ : Space) = ‖ξ‖⁻¹ • ξ := by
  have hΛ : 0 < d.Λ := pow_pos two_pos _
  constructor
  · intro h
    have h₀ : ξ ≠ 0 := norm_pos_iff.mp ((half_pos hΛ).trans_le h.1.1)
    exact ⟨h.1,unit ξ,h.2,Initial.Differentiate.unit_apply h₀⟩
  · rintro ⟨h,θ,hθ,he⟩
    have h₀ : ξ ≠ 0 := norm_pos_iff.mp ((half_pos hΛ).trans_le h.1)
    have h₁ : unit ξ = θ := Subtype.ext ((Initial.Differentiate.unit_apply h₀).trans he.symm)
    exact ⟨h,h₁ ▸ hθ⟩

/-- The set `𝒟` consists of the pairs of distinct centres of `Γ(Ω)` with `r_o ≥ r_*`. These are the
two orders of the elements of `𝒫`, which are two-element sets. -/
theorem orders_spec : (∀ ν ν' : Sphere, (ν,ν') ∈ d.orders ↔ ν ∈ d.system.centres d.Ω ∧
      ν' ∈ d.system.centres d.Ω ∧ ν ≠ ν' ∧ C.caps.r ≤ d.radius (ν,ν')) ∧
    (∀ ν ν' : Sphere, (ν,ν') ∈ d.orders ↔ s(ν,ν') ∈ d.pairs) ∧
    (∀ o ∈ d.orders, o.swap ∈ d.orders) ∧ ∀ P ∈ d.pairs, ¬P.IsDiag := by
  have h (ν ν' : Sphere) : (ν,ν') ∈ d.orders ↔ ν ∈ d.system.centres d.Ω ∧
      ν' ∈ d.system.centres d.Ω ∧ ν ≠ ν' ∧ C.caps.r ≤ d.radius (ν,ν') := by
    refine CapSystem.mem_orderedPairs.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    rw [CapSystem.Separated,CapSystem.r,radius,Λ,Real.sqrt_eq_rpow]
    rfl
  refine ⟨h,fun ν ν' => (h ν ν').trans (CapSystem.mem_separatedPairs.trans ?_).symm,
    fun o ho => CapSystem.orderedPairs_swap ho,fun P hP => CapSystem.not_isDiag hP⟩
  rw [radius,Λ,Real.sqrt_eq_rpow]

theorem radius_swap (o : Sphere × Sphere) : d.radius o.swap = d.radius o :=
  congrArg (√d.Λ * ·) (norm_sub_rev _ _)

end PrefixClass

namespace SignedTest

variable (t : SignedTest C κ)

/-! ### The masses, the cap fields and the ordered data -/

/-- The choices of `p`, `j`, `Ω` with the representative. -/
def choice : SpectralChoice t.X where
  j := t.j
  r := t.r
  k := t.k
  h := t.h
  datum := t.represents.datum

/-- The mass `γ_ν = (∫ η_ν|h|² dξ)^{1/2}`. -/
def γ (ν : Sphere) : ℝ := t.system.γ t.h ν

/-- The cap field `V_ν = ∫ e^{iλu_ω} (af)_ω η_ν h dξ`. -/
def V (ν : Sphere) : Event → ℂ := t.X.V t.j t.r t.h ν

/-- `E_o = e²γ_νγ_ν'`. -/
def E (o : Sphere × Sphere) : ℝ := t.e ^ 2 * (t.γ o.1 * t.γ o.2)

/-- `W_o = E_o ℛ_j(r_o)`. -/
def W (o : Sphere × Sphere) : ℝ := t.E o * commonKernel t.j (t.radius o)

/-- The spectral section `𝒞_o[B] = ∫ e^{iΦ} B η_ν(ω) h(ξ) η_ν'(ω') conj (h(ξ')) dξ dξ'` for the
ordered pair `o`, with the value zero where the integral does not converge absolutely. -/
def frequencySection (o : Sphere × Sphere) (B : Event → Space × Space → ℂ) (q : Event) : ℂ :=
  pairSection t.X.phase (t.weight o.1) (t.weight o.2) t.h B q

/-- The ordered integral `I_o[B]` over the slab with `dV = n dt dμ_t`. -/
def I (o : Sphere × Sphere) (B : Event → Space × Space → ℂ) : ℂ :=
  pairing t.X.phase (t.weight o.1) (t.weight o.2) t.h t.X.dV B

/-- The ordered integral `I_{o,s}[B]` over the slice at the time `s` with `dμ_s`. -/
def It (o : Sphere × Sphere) (s : ℝ) (B : Event → Space × Space → ℂ) : ℂ :=
  pairing t.X.phase (t.weight o.1) (t.weight o.2) t.h (PairChoice.timeFace t.X s) B

/-- `Z_o = I_o[c₊F U(G)]`, evaluated anew for each order. -/
def Z (o : Sphere × Sphere) : ℂ := t.I o fun q z => firstRow t.X.phase t.F t.F q z 2

/-- `X_o = I_o[C(VF)U(G)]`, evaluated anew for each order. -/
def crossRow (o : Sphere × Sphere) : ℂ := t.I o fun q z => secondRow t.X.phase t.F t.F q z 0

/-- `⟨v,w⟩₁ = ∫ v conj w dV`, linear in the first slot. -/
def slabInner (v w : Event → ℂ) : ℂ := ∫ q, v q * conj (w q) ∂t.X.dV

/-- An order `o = (ν,ν') ∈ 𝒟` gives a prepared pair with the same prefix and representative. -/
def datum {o : Sphere × Sphere} (ho : o ∈ t.orders) : PairDatum C κ where
  S := t.S
  η := t.η
  X := t.X
  Xo := t.Xo
  Yo := t.Yo
  lo := t.lo
  hi := t.hi
  field := t.field
  pair := { t.choice with ν := ![o.1,o.2], mem := ho }

/-! ### The conventions -/

/-- The representative is a Borel function in `L²(dξ)` with the class `h₀`, zero off `A_Ω`. The
numbers of the test are nonnegative. -/
theorem spec : (t.η ∈ Ioc (0:ℝ) (1/64) ∧ 1 ≤ t.Λ ∧ 0 < t.e ∧ t.e = t.η * (1/64) ^ t.r) ∧
    (Measurable t.h ∧ MemLp t.h 2 MeasureTheory.volume ∧ (∀ ξ ∉ t.support, t.h ξ = 0) ∧
      t.h =ᵐ[MeasureTheory.volume] t.h₀.val ∧
      eLpNorm t.h 2 MeasureTheory.volume = ‖t.h₀.val‖ₑ) ∧
    ((∀ ν, 0 ≤ t.γ ν) ∧ (∀ o, 0 ≤ t.E o) ∧ 0 ≤ t.energy) ∧
    ∀ ν ∈ t.system.Γ, t.γ ν = √(∫ ξ, t.weight ν (unit ξ) * ‖t.h ξ‖ ^ 2) :=
  ⟨⟨t.X.size,one_le_pow₀ one_le_two,t.X.e_pos t.r,rfl⟩,
    ⟨t.represents.borel,t.represents.datum.square,t.represents.off,t.represents.ae_eq,
      t.represents.norm⟩,
    ⟨fun ν => t.system.γ_nonneg t.h ν,fun _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg (t.system.γ_nonneg _ _) (t.system.γ_nonneg _ _)),
      mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩,
    fun _ hν => t.system.γ_eq hν t.represents.datum⟩

/-- The two cap fields are those of `st:p1-adjoint:identity` for the weights and `h`. -/
theorem V_eq (ν : Sphere) : t.V ν = nullField t.X.phase t.Λ t.f (t.weight ν) t.h := by
  have d : Datum (annulus ((2:ℝ) ^ t.j)) t.h := t.represents.datum.mono (t.system.cell_subset _)
  funext q
  refine (t.X.V_apply d).trans (setIntegral_congr_fun
    (Spectral.annulus_support (pow_pos two_pos _)).compact.measurableSet fun ξ _ => ?_)
  exact mul_assoc _ _ _

/-- The symbol is the family `χ₀τ(b-1)^p` of `st:p1-adjoint:identity`. -/
theorem F_eq : t.F = cutFamily t.X.phase (fun q => C.χ₀ q.2) t.r := rfl

/-- The geometric scalars of the current order: `s, q, U, V, Φ, c₊, C`, the nonaffinity
`d' = k(N',N') - N'(log n)` and the coefficient `H = τ' - d' - 2L'q/q`. -/
theorem scalars (q : Event) (θ θ' : Sphere) (l l' : ℝ) :
    let P := t.X.phase
    let D := t.X.datum.slab
    let d' := D.k q (t.X.N q θ') (t.X.N q θ') -
      diff t.X.time (fun p => Real.log (D.n p)) q ((0:ℝ),t.X.N q θ')
    (Canonical.s P q θ θ' = D.slice q (t.X.N q θ) (t.X.N q θ') ∧
      Canonical.q P q θ θ' = Canonical.s P q θ θ' - 1) ∧
    (Canonical.U P q θ θ' = t.X.N q θ - Canonical.s P q θ θ' • t.X.N q θ' ∧
      Canonical.V P q θ θ' = t.X.N q θ' - Canonical.s P q θ θ' • t.X.N q θ) ∧
    (Canonical.Φ P q θ θ' l l' = l * P.phase θ q - l' * P.phase θ' q ∧
      Canonical.cPlus P q θ θ' l' = Complex.I * ((t.X.b q θ)⁻¹ : ℝ) /
        ((l' * Canonical.q P q θ θ' : ℝ) : ℂ) ∧
      Canonical.cPair P q θ θ' l l' = 1 / (l * l' * Canonical.q P q θ θ' ^ 2)) ∧
    secondCoefficient P q θ θ' = t.X.tau q θ' - d' -
      2 * diff t.X.time (fun p => Canonical.q P p θ θ') q (t.X.L q θ') / Canonical.q P q θ θ' :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

/-- The multipliers of `Z_o` and `X_o` are `c₊F U(G)` and `C(VF)U(G)` with `F = f_ω`, `G = f_ω'`,
where `U(G)` and `V(F)` are the derivatives along spatial vectors at fixed angles. -/
theorem rows (q : Event) (z : Space × Space) :
    let P := t.X.phase
    let F := fun p => t.F p (unit z.1)
    let G := fun p => t.F p (unit z.2)
    firstRow P t.F t.F q z 2 = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
      (F q * diff t.X.time G q ((0:ℝ),Canonical.U P q (unit z.1) (unit z.2))) ∧
    secondRow P t.F t.F q z 0 = (Canonical.cPair P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ : ℂ) *
      (diff t.X.time F q ((0:ℝ),Canonical.V P q (unit z.1) (unit z.2)) *
        diff t.X.time G q ((0:ℝ),Canonical.U P q (unit z.1) (unit z.2))) := ⟨rfl,rfl⟩

/-! ### The ordered integrals -/

section Integrals

variable {o : Sphere × Sphere} (ho : o ∈ t.orders)

include ho in
/-- The spectral section is the integral over the product `Y_o` of the two annular caps with the
product of the restricted Lebesgue measures. -/
theorem frequencySection_eq (B : Event → Space × Space → ℂ) (q : Event) :
    t.frequencySection o B q = ∫ z, Complex.exp (Complex.I *
        ↑(‖z.1‖ * t.X.phase.phase (unit z.1) q - ‖z.2‖ * t.X.phase.phase (unit z.2) q)) * B q z *
          (t.weight o.1 (unit z.1) : ℂ) * (t.weight o.2 (unit z.2) : ℂ) * t.h z.1 * conj (t.h z.2)
      ∂(volume.restrict {ξ | ξ ∈ annulus t.Λ ∧ unit ξ ∈ t.system.B o.1}).prod
        (volume.restrict {ξ | ξ ∈ annulus t.Λ ∧ unit ξ ∈ t.system.B o.2}) := by
  let d := t.datum ho
  have h₁ : t.frequencySection o B q = ∫ z, d.density B q z ∂d.frequencies := by
    rw [d.frequencies_eq]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => d.density_off q hz).symm
  exact h₁.trans (integral_congr_ae (.of_forall fun z => d.density_eq q z))

/-- Where the section does not converge absolutely its value is zero. -/
theorem frequencySection_undef (o : Sphere × Sphere) (B : Event → Space × Space → ℂ) (q : Event)
    (h : ¬Integrable (pairDensity t.X.phase (t.weight o.1) (t.weight o.2) t.h B q)) :
    t.frequencySection o B q = 0 := integral_undef h

/-- The ordered integrals integrate the spectral section over the slab and over the slices. -/
theorem integrals (o : Sphere × Sphere) (B : Event → Space × Space → ℂ) :
    t.I o B = ∫ q, t.frequencySection o B q ∂t.X.dV ∧
    ∀ s, t.It o s B = ∫ x, t.frequencySection o B (s,x) ∂t.X.sliceMeasure s :=
  ⟨rfl,fun s => pairing_slice s⟩

/-- They are the integrals of the prepared pair, also in the opposite order. -/
theorem datum_integrals (B : Event → Space × Space → ℂ) (s : ℝ) :
    (t.datum ho).I B = t.I o B ∧ (t.datum ho).It s B = t.It o s B ∧
    (t.datum ho).swap.I B = t.I o.swap B ∧ (t.datum ho).swap.It s B = t.It o.swap s B :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- For an absolutely integrable density the notation is the total Bochner integral for the product
of the physical measure with the two restricted Lebesgue measures. -/
theorem totals {B : Event → Space × Space → ℂ} :
    ((t.datum ho).Admissible t.X.dV B → t.I o B = ∫ w : Event × (Space × Space),
      (t.datum ho).density B w.1 w.2 ∂t.X.dV.prod (t.datum ho).frequencies) ∧
    ∀ s, (t.datum ho).Admissible (PairChoice.timeFace t.X s) B →
      t.It o s B = ∫ w : Space × (Space × Space), (t.datum ho).density B (s,w.1) w.2
        ∂(t.X.sliceMeasure s).prod (t.datum ho).frequencies :=
  ⟨(t.datum ho).I_eq,fun _ => (t.datum ho).It_eq.2⟩

/-- The numbers of the prepared pair. -/
theorem datum_numbers : (t.datum ho).Λ = t.Λ ∧ (t.datum ho).r = t.radius o ∧
    (t.datum ho).e = t.e ∧ (t.datum ho).E = t.E o ∧ (t.datum ho).γ 0 = t.γ o.1 ∧
    (t.datum ho).γ 1 = t.γ o.2 ∧ (t.datum ho).pair.h = t.h ∧ (t.datum ho).f = t.f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Integrals

/-- On `L²(dV;ℂ)` the pairing `⟨v,w⟩₁` is the inner product of mathlib with the arguments in the
order `w, v`. -/
theorem slabInner_eq {v w : Event → ℂ} (hv : MemLp v 2 t.X.dV) (hw : MemLp w 2 t.X.dV) :
    t.slabInner v w = ⟪hw.toLp w,hv.toLp v⟫_ℂ ∧ Integrable (fun q => v q * conj (w q)) t.X.dV := by
  refine ⟨?_,hv.integrable_mul (q := 2) hw.star⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp,hw.coeFn_toLp] with q h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply]

end SignedTest

end Curvature.Aggregation
