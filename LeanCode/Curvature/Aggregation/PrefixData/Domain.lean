import Curvature.Aggregation.PrefixData.Initial
import Curvature.Aggregation.PrefixData.Norms
import Curvature.Optical.Buffer.SeedBound

/-!
# The conditional optical domain of a selected prefix

The subdomain `D₀` of `st:fd147-3:notation`. Its parameters are fields (1)–(3) of the prefix data
with the comparison `Λ_g = 2e²`, one exponent in `(0,1/2)` with a seed bound, and `C_br ≥ 1`. They
precede the multipliers `C₀,M` and the product. A datum of `D₀` is a prefix input with provisional
inputs, a normal record at distortion bound one and qualitative charts on the same product, with
the two terminal rows at `C_br η` and one linear isometry at every point for the normals of all
angles. It is imposed only where it is named, and it contains no frequency partition.
-/

open MeasureTheory Set
open scoped ContDiff Curvature.Optical.Slab ENNReal RealInnerProductSpace
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (SeedBound.Witness mapNorm)
open Optical.Lapse (prefixParameters prefixRatio)
open Optical.NormalData (Event Sign minus)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

/-! ### The common isometry -/

section Isometry
variable {S Λ : ℝ}

/-- At each point of the closed slab one linear isometry `Q` from Euclidean space to the tangent
space of the slice satisfies `|N_ω - Qω| + ‖d_ωN - Q|_{T_ωS²}‖ ≤ δ` for all angles, where
`N = b∇(-u_-)`. The operator norm uses the round metric on the domain and the slice metric. -/
def CommonIsometry (T : TransportedDatum S) (δ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x : Space, ∃ Q : Space →L[ℝ] Space,
    (∀ v w, T.slab.slice (t,x) (Q v) (Q w) = ⟪v,w⟫) ∧ ∀ θ : Sphere,
      T.slab.length (t,x) (T.V minus (t,x) θ - Q θ) +
        mapNorm T.slab (t,x) (angularD (T.V minus (t,x)) θ - Q.comp (planeAt θ).subtypeL) ≤ δ

/-- The isometry in the form of the alignment of a buffer slab with the phase `u_-`. -/
theorem CommonIsometry.frame {T : TransportedDatum S} {δ : ℝ} (H : CommonIsometry T δ)
    (h : UniformDatum T Λ) : ∀ t ∈ Icc 0 S, ∀ x, ∃ Q : Space →L[ℝ] Space,
      (∀ v w, (h.buffer minus).slab.slice (t,x) (Q v) (Q w) = ⟪v,w⟫) ∧ ∀ θ : Sphere,
        (h.buffer minus).slab.length (t,x) ((h.buffer minus).N (t,x) θ - Q θ) +
          mapNorm (h.buffer minus).slab (t,x)
            ((h.buffer minus).dN (t,x) θ - Q.comp (planeAt θ).subtypeL) ≤ δ := by
  intro t ht x
  obtain ⟨Q,h₁,h₂⟩ := H t ht x
  have hN : (h.buffer minus).N (t,x) = T.V minus (t,x) :=
    funext fun θ => congrArg Prod.snd (T.phase_N (σ := minus) (θ := θ) (p := (t,x)) ht)
  refine ⟨Q,h₁,fun θ => ?_⟩
  rw [Buffer.BufferSlab.dN,hN]
  exact h₂ θ

end Isometry

/-- The pointwise supremum bounds the magnitude at each point of the face. -/
theorem le_pointSup {S c r : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {m : Event → ℝ}
    {q : Event} (hq : q ∈ faceSet T σ θ c r) : ENNReal.ofReal |m q| ≤ pointSup T σ θ c r m :=
  le_iSup₂_of_le (f := fun q (_ : q ∈ faceSet T σ θ c r) => ENNReal.ofReal |m q|) q hq le_rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Provisional inputs on the selected product -/

namespace Base

variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The conditions of `st:fd152-2:inputs` on the selected product which are not fields of its
normal record: the bounds (B1)–(B4) at `m`, a bounded second form, bounded first and second spatial
derivatives of `(n,g)`, and a `C¹` path of `1-n` in the homogeneous space. -/
structure IsProvisional : Prop where
  bounds : X.record.datum.geometry.Bounds X.record.q.m
  second_bounded : ∃ B : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 X.S) (x : Bel.ChartSpace),
    Green.LogLapse.K (X.record.datum.framed.leaf_riemannian ht)
      (X.record.datum.framed.leafK t) x ≤ B
  derivatives : ∃ B : ℝ, ∀ t ∈ Icc 0 X.S, ∀ x : Bel.ChartSpace,
    max ‖Parabolic.spatialDeriv X.record.datum.framed.n (t,x)‖
        ‖Parabolic.spatialDeriv X.record.datum.framed.g (t,x)‖ ≤ B ∧
      max ‖Parabolic.spatialDeriv (Parabolic.spatialDeriv X.record.datum.framed.n) (t,x)‖
        ‖Parabolic.spatialDeriv (Parabolic.spatialDeriv X.record.datum.framed.g) (t,x)‖ ≤ B
  lapse_path : HomogeneousPath X.record.datum.framed

/-- The type of provisional inputs with the choices, the signed cap input and the sizes of X. -/
abbrev ProvisionalInputs : Type :=
  Inputs C.low.choices X.record.datum.input X.record.datum.threshold X.S X.record.q.d
    (X.record.q.sizes X.record.unit)

/-- The provisional inputs on the product of X, with its frame, phases and cap. -/
def IsProvisional.inputs {X : Base.{u} C μ ε} (h : X.IsProvisional) : X.ProvisionalInputs where
  toGeometry := X.record.datum.geometry
  input := (X.record.capSize_le.2.2.2 X.record.datum.s).trans_le
    (X.initial.1.2.1.trans (X.initial.1.2.2.1.trans
      (X.initial.1.2.2.2.1.trans X.initial.1.2.2.2.2.1)))
  initial := X.record.datum.initial
  bounds := h.bounds
  half y hy := ((X.record.lapse hy.1).1 y.2).1
  second_bounded := h.second_bounded
  derivatives := h.derivatives
  lapse_path := h.lapse_path
  curvature_path := X.record.datum.curvature_path

/-- The product of X satisfies the conditions exactly if it carries provisional inputs. -/
theorem isProvisional_iff :
    X.IsProvisional ↔ ∃ I : X.ProvisionalInputs, I.toGeometry = X.record.datum.geometry := by
  refine ⟨fun h => ⟨h.inputs,rfl⟩,fun ⟨I,hI⟩ => ?_⟩
  obtain ⟨⟨G,h₁,h₂,h₃⟩,h₄,h₅,h₆,h₇,h₈⟩ := I
  obtain rfl : G = X.record.datum.geometry := hI
  exact ⟨h₃,h₅,h₆,h₇⟩

theorem IsProvisional.transported {X : Base.{u} C μ ε} (h : X.IsProvisional) :
    h.inputs.transported = X.T ∧ h.inputs.orientation = X.orientation := ⟨rfl,rfl⟩

end Base

/-! ### The parameters -/

/-- The parameters of `D₀`, fixed before `C₀,M` and the product. They consist of fields (1)–(3)
at `Λ_g = 2e²`, an exponent in `(0,1/2)` for the seed geometry with the witnesses of its bound, and
the optical constant `C_br`. -/
structure DomainChoices (p : Parameters A) extends BaseChoices p where
  ratio : Λ = prefixRatio
  exponent : ℝ
  exponent_mem : exponent ∈ Ioo (0:ℝ) (1/2)
  seed : SeedBound.Witness low.choices.seed
  Cbr : ℝ
  one_le_Cbr : 1 ≤ Cbr

/-- All parameters exist, for every choice of fields (1)–(3) at `Λ_g = 2e²`, every exponent and
every `C_br ≥ 1`. -/
theorem exists_domainChoices (C : BaseChoices p) (hC : C.Λ = prefixRatio) {β K : ℝ}
    (hβ : β ∈ Ioo (0:ℝ) (1/2)) (hK : 1 ≤ K) :
    ∃ D : DomainChoices p, D.toBaseChoices = C ∧ D.exponent = β ∧ D.Cbr = K := by
  obtain ⟨W⟩ := Buffer.SeedBound.exists_witness C.low.choices.seed hβ
  exact ⟨⟨C,hC,β,hβ,W,K,hK⟩,rfl,rfl,rfl⟩

namespace DomainChoices

variable (C : DomainChoices p)

/-- The common exterior witnesses use the parameters of the normal prefix, and the comparison
constant of the normal record at distortion bound one is `Λ_g = 2e²`. -/
theorem par_normal : C.ext.par = prefixParameters A ∧ C.Λ = prefixConstant 1 ∧
    prefixConstant 1 = 2 * Real.exp 2 := by
  have h : C.ext.par.Λ = prefixRatio := C.par_eq.1.trans C.ratio
  have h₁ := C.par
  refine ⟨?_,?_,by rw [prefixConstant,mul_one]⟩
  · rw [h₁] at h ⊢
    exact congrArg (fun q : {q : ℝ // prefixRatio ≤ q} => comparedParameters A q.2)
      (Subtype.ext (h : C.Λ = prefixRatio) : (⟨C.Λ,C.ratio_le⟩ : {q : ℝ // prefixRatio ≤ q}) =
        ⟨prefixRatio,le_rfl⟩)
  · rw [C.ratio,prefixConstant,mul_one,prefixRatio]

/-- The radial companion `ψ = χ_{5R/2,3R}`. -/
def ψ : Space → ℝ := Buffer.cutoff (5 * C.R / 2) (3 * C.R)

/-- `ψ` is smooth with values in `[0,1]`, so `M_ψ = 1`. It is one for `|x| ≤ 5R/2` and zero for
`|x| ≥ 3R`. -/
theorem ψ_spec : ContDiff ℝ ∞ C.ψ ∧ (∀ x, C.ψ x ∈ Icc (0:ℝ) 1 ∧ |C.ψ x| ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 5 * C.R / 2 → C.ψ x = 1) ∧ ∀ x, 3 * C.R ≤ ‖x‖ → C.ψ x = 0 := by
  have hR : 0 < C.R := C.ext.R_pos
  have h₁ : 0 < 5 * C.R / 2 := by positivity
  have h₂ : 5 * C.R / 2 < 3 * C.R := by linarith
  refine ⟨Buffer.cutoff_smooth _ _,fun x => ?_,
    fun x hx => Buffer.cutoff_one h₁ h₂ (mem_closedBall_zero_iff.mpr hx),
    fun x hx => Buffer.cutoff_zero h₁ h₂ hx⟩
  have h : C.ψ x ∈ Icc (0:ℝ) 1 := Buffer.cutoff_mem _ _ x
  exact ⟨h,(abs_of_nonneg h.1).trans_le h.2⟩

end DomainChoices

/-! ### The domain -/

/-- **Definition** `st:fd147-3:notation`, the domain `D₀`. The distortion bound is at most the
threshold of the exterior lemma. The charts start from the projection bases of field (2). The first
two terminal rows include both signs, all angles and all levels. -/
structure Domain (C : DomainChoices p) {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) where
  exterior : μ.d ≤ C.low.exterior.d₀
  provisional : X.IsProvisional
  normal : NormalRecord provisional.inputs 1
  labels : provisional.inputs.Qualitative normal.comparison
  plane : labels.plane = X.plane
  first : runningRow X.T 0 X.S ≤ ENNReal.ofReal (C.Cbr * X.record.q.η)
  second : runningRow X.T 1 X.S ≤ ENNReal.ofReal (C.Cbr * X.record.q.η)
  isometry : CommonIsometry X.T (1/2400)

namespace Domain

variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    (D : Domain C X)

include D in
/-- The numbers of `D₀`: the distortion bound is at most one and at most `d₀`, the tests on `η` and
on `M²ε` are independent, and the multipliers are arbitrary above `max(16,C_prep)` and one. -/
theorem numbers : (0 < μ.d ∧ μ.d ≤ min 1 C.low.exterior.d₀) ∧
    X.record.q.η ≤ C.optical ∧ μ.M ^ 2 * ε ≤ C.energy ∧ 2 ≤ C.low.Cprep ∧
    max 16 C.low.Cprep ≤ μ.C₀ ∧ 1 ≤ μ.M ∧ X.record.q.η = μ.C₀ * (μ.M * ε) :=
  ⟨⟨μ.range.1,le_min μ.range.2 D.exterior⟩,X.optical,X.energy,C.low.two_le_Cprep,μ.lower,
    μ.one_le_M,X.numbers.2.1.2.1⟩

include D

/-- The metric comparison and the uniform bounds of the product at `Λ_g = 2e²`. -/
theorem uniform : UniformDatum X.T (prefixConstant 1) := D.provisional.inputs.uniformDatum
  D.normal.comparison

/-- The graph and angular charts and their inverses are jointly smooth up to both caps. -/
theorem lifts_smooth (σ : Sign) (θ : Sphere) :
    Slab.Smooth (Icc 0 X.S) (fun q => D.labels.graph σ θ q.1 q.2) ∧
    Slab.Smooth (Icc 0 X.S) (fun q : Event => (D.labels.graph σ θ q.1).symm q.2) ∧
    Slab.Smooth (Icc 0 X.S) (fun q => D.labels.angular σ θ q.1 q.2) ∧
    Slab.Smooth (Icc 0 X.S) (fun q : Event => (D.labels.angular σ θ q.1).symm q.2) :=
  D.labels.toLabelCharts.lifts_smooth σ θ

omit D in
theorem size_nonneg : 0 ≤ C.Cbr * X.record.q.η :=
  mul_nonneg (zero_le_one.trans C.one_le_Cbr) (X.record.capSize_le.1.trans
    (X.initial.1.2.1.trans (X.initial.1.2.2.1.trans
      (X.initial.1.2.2.2.1.trans X.initial.1.2.2.2.2.1))))

/-- The suprema in the second row are pointwise. At every point of the closed slab, also at both
caps, `|τ| + |b-1| ≤ C_br η` for both signs and all angles. -/
theorem scalars (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    |PhaseSlab.tau (X.T.phase σ) q θ| + |X.T.b σ q θ - 1| ≤ C.Cbr * X.record.q.η := by
  have h (m : Event → ℝ) := le_pointSup (T := X.T) (σ := σ) (θ := θ) (m := m) ⟨hq,rfl⟩
  have h₁ : supremumRow X.T σ θ (X.T.v σ q θ) X.S ≤ runningRow X.T 1 X.S :=
    le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le (X.T.v σ q θ) le_rfl))
  refine (ENNReal.ofReal_le_ofReal_iff (size_nonneg (X := X))).mp (le_trans ?_ (h₁.trans D.second))
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),supremumRow]
  exact add_le_add (le_add_of_nonneg_of_le zero_le
    (h fun q => PhaseSlab.tau (X.T.phase σ) q θ)) (h fun q => X.T.b σ q θ - 1)

/-- On `{u_- = v}` use `v_- = -u_-` at level `-v`, with unit normal `b∇v_- = N`. -/
theorem minus_scalars {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    |PhaseSlab.tau X.phase q θ| + |X.defect q θ| ≤ C.Cbr * X.record.q.η := by
  have h := D.scalars minus hq θ
  rwa [← X.T.phase_b hq] at h

end Domain

/-! ### Small inputs -/

/-- A property of the data in `D₀` holds for sufficiently small inputs if it holds below one size
threshold in `(0,1/64]`, which is chosen before the multipliers, the product and the charts. -/
def DomainChoices.Small (C : DomainChoices p) (P : ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε), Domain C X → Prop) : Prop :=
  ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε)
    (D : Domain C X), X.record.q.η ≤ η₀ → P X D

/-- Finitely many thresholds have a common minimum. -/
theorem DomainChoices.small_all {C : DomainChoices p} {ι : Type*} [Finite ι]
    {P : ι → ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε),
      Domain C X → Prop} (h : ∀ i, C.Small (P i)) : C.Small fun X D => ∀ i, P i X D := by
  choose η₀ h₀ h using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1/64,⟨by norm_num,le_rfl⟩,fun _ _ _ i => (hι.false i).elim⟩
  · obtain ⟨i,hi⟩ := Finite.exists_min η₀
    exact ⟨η₀ i,h₀ i,fun X D hX j => h j X D (hX.trans (hi j))⟩

end Curvature.Aggregation.PrefixData
