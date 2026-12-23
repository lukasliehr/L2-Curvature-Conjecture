import Curvature.Aggregation.PrefixData.Domain
import Curvature.Aggregation.PrefixData.Fields
import Curvature.Aggregation.PrefixData.Witnesses
import Curvature.Aggregation.Prepared.Choices
import Curvature.Aggregation.Prepared.Labels
import Curvature.Aggregation.SignedPrefix.Face
import Curvature.Optical.MassiveShear.Estimates.Statement

/-!
# Individual caps of a selected prefix

The data `D₁` of `st:fd147-3:parameters`. The angular assembly parameters, `r_* ≥ 1`, `d_in ≤ 1/4`
and one set of angular witnesses for the powers `-4,…,3` follow the parameters of `D₀`. A datum of
`D₁` is a datum of `D₀` with any cap systems that satisfy the radius tests, without a test on `K` or
`A`. The individual estimates are stated for one number `H` and a separate number `K_sh`, on the
signed prefixes formed from the product, its transported graphs and the caps.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (AssemblyChoices aperture)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Parameters of the individual caps -/

/-- The parameters of `D₁` before the caps. The assembly has the exterior witnesses, the profiles
and the seed of the prefix. The witnesses for the list `V ∪ (V-1) = {-4,…,3}` with `V = {-3,…,3}`
are at `r_*` and at the upper diameter `d_in = tests.dIn`. A further bound of the aperture from the
shear comparison is allowed. -/
structure IndividualChoices (p : Parameters A) extends DomainChoices p where
  assembly : AssemblyChoices p
  exterior_eq : assembly.toExteriorChoices = ext
  seed_eq : assembly.seed = low.choices.seed
  /-- The seed bound is a bound of norms. -/
  size_nonneg : 0 ≤ assembly.I₀
  r : ℝ
  one_le_r : 1 ≤ r
  tests : AngularTests
  powers_eq : tests.powers = rayPowers lapseList
  witness : IsAngularWitness assembly one_le_r tests
  cShear : ℝ
  cShear_pos : 0 < cShear

/-- The parameters exist for all assembly choices with the exterior witnesses and the seed of the
prefix, every `r_* ≥ 1`, every `d_in ∈ (0,1/4]` and every shear bound. -/
theorem exists_individualChoices (C : DomainChoices p) (P : AssemblyChoices p)
    (hP : P.toExteriorChoices = C.ext) (hs : P.seed = C.low.choices.seed) (hI : 0 ≤ P.I₀)
    {r d b : ℝ} (hr : 1 ≤ r) (hd : d ∈ Ioc (0:ℝ) (1/4)) (hb : 0 < b) :
    ∃ D : IndividualChoices p, D.toDomainChoices = C ∧ D.assembly = P ∧ D.r = r ∧
      D.tests.dIn = d ∧ D.cShear = b := by
  obtain ⟨T,h₁,h₂,h₃⟩ := exists_angularWitness P (V := rayPowers lapseList)
    (mem_rayPowers.mpr ⟨0,by simp,by simp⟩) (mem_rayPowers.mpr ⟨-1,by simp,by simp⟩) hr hd
  exact ⟨⟨C,P,hP,hs,hI,r,hr,T,h₁,h₃,b,hb⟩,rfl,rfl,rfl,h₂,rfl⟩

namespace IndividualChoices

variable (C : IndividualChoices p)

/-- The bound `c_F` of the buffer. -/
def cF : ℝ := aperture C.assembly.toPreparation C.assembly.I₀

/-- The bound `min(c_{*,0},c_F,1/512)` of the aperture, with the further shear bound. -/
def ceiling : ℝ := min (min C.tests.c C.cF) (min C.cShear (1/512))

theorem ceiling_pos : 0 < C.ceiling :=
  lt_min (lt_min C.tests.c_pos (aperture_pos C.assembly C.size_nonneg))
    (lt_min C.cShear_pos (by norm_num))

/-- The assembly has the output radius `R` and the cutoff `ι = χ₀` of the prefix. -/
theorem assembly_eq : C.assembly.R = C.R ∧ C.assembly.ι = C.χ₀ ∧ C.assembly.ϑ = C.ϑ ∧
    C.assembly.par = C.ext.par ∧ C.assembly.toPreparation = C.buffer := by
  have h : C.assembly.toPreparation = C.buffer := by
    have h₁ := C.exterior_eq
    have h₂ := C.seed_eq
    rw [show C.assembly.toPreparation = ⟨C.assembly.toExteriorChoices,C.assembly.seed⟩ from rfl,h₁]
    exact congrArg _ h₂
  exact ⟨congrArg (·.R) C.exterior_eq,congrArg (·.ι) C.exterior_eq,congrArg (·.ϑ) C.exterior_eq,
    congrArg (·.par) C.exterior_eq,h⟩

/-- The witnesses for the list `V = {-3,…,3}`. All numbers are the same. -/
def restricted : AngularTests := restrictTests C.tests (V := lapseList)
  (C.powers_eq ▸ Finset.subset_union_left) (mem_lapseList.mpr ⟨0,by simp,by simp⟩)
    (mem_lapseList.mpr ⟨-1,by simp,by simp⟩)

/-- The restricted numbers are angular witnesses for the list V. -/
theorem restricted_witness : IsAngularWitness C.assembly C.one_le_r C.restricted :=
  C.witness.restrict _ _ _

/-- The larger list is `-4,…,3` and the smaller one is `-3,…,3`. The bases of the fixed-time and ray
estimates and all other numbers agree. -/
theorem restricted_spec :
    ((∀ a, a ∈ C.tests.powers ↔ ∃ n : ℤ, n ∈ Icc (-4) 3 ∧ (n : ℝ) = a) ∧
      ∀ a, a ∈ C.restricted.powers ↔ ∃ n : ℤ, n ∈ Icc (-3) 3 ∧ (n : ℝ) = a) ∧
    (C.restricted.fixed = C.tests.fixed ∧ C.restricted.B₀ = C.tests.B₀) ∧
    (C.restricted.ray = C.tests.ray ∧ C.restricted.C₁ = C.tests.C₁ ∧
      C.restricted.Kr = C.tests.Kr) ∧ C.restricted.Weaker C.tests :=
  ⟨⟨fun _ => C.powers_eq ▸ mem_rayPowers,fun _ => mem_lapseList⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,
    ⟨C.powers_eq ▸ Finset.subset_union_left,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,le_rfl,le_rfl,le_rfl,
      fun _ => le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl,le_rfl⟩⟩⟩

end IndividualChoices

/-- The caps of a datum of `D₁`. All cap systems of `st:aggregation:caps` with `0 < d₀ ≤ d_in`,
`0 < c₀ ≤ 1`, any macrocap count and the radius tests are allowed. -/
structure IndividualCaps (C : IndividualChoices p) where
  caps : CapConstants
  r_eq : caps.r = C.r
  diameter : caps.d₀ ≤ C.tests.dIn
  radius : caps.c ≤ C.ceiling
  ray : 192 * C.tests.C₁ * Real.exp C.tests.Kr * caps.c ≤ caps.r
  system : ∀ j, CapSystem caps j

namespace IndividualCaps

variable {C : IndividualChoices p} (κ : IndividualCaps C)

/-- The radius tests `0 < c_* ≤ min(c_{*,0},c_F,1/512)` and `192C₁e^{K_ray}c_* ≤ r_*`, with the
ranges of the other constants. -/
theorem spec : (0 < κ.caps.c ∧ κ.caps.c ≤ min C.tests.c (min C.cF (1/512)) ∧
      κ.caps.c ≤ C.cShear) ∧
    192 * C.tests.C₁ * Real.exp C.tests.Kr * κ.caps.c ≤ C.r ∧
    κ.caps.d₀ ∈ Ioc 0 C.tests.dIn ∧ κ.caps.c₀ ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ κ.caps.K₀ := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp κ.radius
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  exact ⟨⟨κ.caps.c_mem.1,le_min h₃ (le_min h₄ h₆),h₅⟩,κ.r_eq ▸ κ.ray,
    ⟨κ.caps.d₀_mem.1,κ.diameter⟩,κ.caps.c₀_mem,κ.caps.one_le_K₀⟩

/-- A partition into cells of diameter `d₀` satisfies the conditions at the upper diameter `d_in`,
with the same caps, weights and separated pairs. -/
def upper (j : ℕ) : CapSystem (κ.caps.withDiameter C.tests.dIn_mem) j :=
  (κ.system j).enlargeCells C.tests.dIn_mem κ.diameter

/-- Every aperture below the bound, every separation factor and every diameter up to `d_in` occur.
The second radius test follows from the margin of the witnesses. -/
theorem exists_caps {a c₀ d : ℝ} (ha : a ∈ Ioc 0 C.ceiling) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (hd : d ∈ Ioc 0 C.tests.dIn) : ∃ κ : IndividualCaps C, κ.caps.c = a ∧ κ.caps.c₀ = c₀ ∧
      κ.caps.d₀ = d ∧ κ.caps.r = C.r := by
  have h₁ : a ≤ C.tests.c := ha.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : a ≤ 1/8 := (ha.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
    (by norm_num)
  obtain ⟨κ,e₁,e₂,e₃,e₄,hs⟩ := exists_capConstants ⟨ha.1,h₂⟩ hc C.one_le_r
    ⟨hd.1,hd.2.trans C.tests.dIn_mem.2⟩
  refine ⟨⟨κ,e₃,e₄ ▸ hd.2,e₁ ▸ ha.2,?_,fun j => (hs j).some⟩,e₁,e₂,e₄,e₃⟩
  rw [e₁,e₃]
  refine le_trans ?_ C.witness.margins.2
  have := C.tests.one_le_C₁
  gcongr

end IndividualCaps

/-- A property of the data in `D₁` holds for sufficiently small inputs if it holds below one size
threshold in `(0,1/64]`. The threshold precedes the aperture, the diameter, the separation factor,
the partitions with their count, the multipliers and the product. -/
def IndividualChoices.Small (C : IndividualChoices p) (P : ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε), Domain C.toDomainChoices X → IndividualCaps C → Prop) :
    Prop :=
  ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε)
    (D : Domain C.toDomainChoices X) (κ : IndividualCaps C), X.record.q.η ≤ η₀ → P X D κ

/-- A property of small data in `D₀` holds on their extensions to `D₁`. -/
theorem IndividualChoices.small_of_domain {C : IndividualChoices p}
    {P : ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε),
      Domain C.toDomainChoices X → Prop} (h : C.toDomainChoices.Small P) :
    C.Small fun X D _ => P X D := by
  obtain ⟨η₀,h₀,h⟩ := h
  exact ⟨η₀,h₀,fun X D _ hX => h X D hX⟩

/-! ### Signed prefixes on the product -/

/-- The signed prefix Z is formed from X. It has the original cap with its sign, the product with
its phases, the increasing branch σ, the projection bases of field (2), the cap systems `s`, and
the transported graphs of L. The face `{u = v}` is the level `-v` of the graph for `v_- = -u_-`. -/
structure Base.IsSigned {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C μ ε) {Λ : ℝ} {h : UniformDatum X.T Λ} (L : LabelCharts h) {K : ℝ} (hK : 1 ≤ K)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign)
    (Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η) : Prop where
  sign : Z.q = X.record.datum.s
  cap : Z.cap = X.record.datum.D
  datum : Z.datum = X.T
  branch : Z.branch = σ
  basis : ∀ θ, Z.charts.basis θ = X.plane minus θ
  graph : ∀ θ, ∀ t ∈ Icc 0 X.S, ∀ z : ℝ × TransportCap.Plane,
    (Z.charts.chart θ).x t z = L.graph minus θ t (-z.1,z.2)
  system : Z.system = s

/-! ### The individual estimates -/

/-- The spatial slots of a spacetime form of order two. -/
def slots (F : Event [×2]→L[ℝ] ℝ) : Tensor Space 0 2 := (TransportCap.spatial (untwo F)).1

/-- The individual estimates with the number `H` and the number `K_sh` of the Borel split and the
cutoff. They use all levels, times and angles, and all caps of the aperture `c_*`. -/
structure IndividualEstimates {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C.toDomainChoices X) (κ : IndividualCaps C)
    {H : ℝ} (hH : 1 ≤ H) (Ksh : ℝ) : Prop where
  /-- Each increasing branch gives a signed prefix with the ordinary and differentiated face data,
  which contain the comparisons of the normal labels, the graphs and the areas. Row (1) of the
  transport data holds for every cap. For the split of the shear estimates, with the constant of the
  angular witnesses, the split bounds hold at `K_sh`. -/
  signed : ∀ σ : Sign, ∃ Z : SignedPrefix (C.signedChoices hH κ.caps) X.S X.record.q.η,
    X.IsSigned D.labels.toLabelCharts hH κ.system σ Z ∧ Z.FaceInput H (3/2) ∧
    (∀ b : TransportCap.Cap Z.transport, b.c = κ.caps.c → b.FirstOrder X.record.q.η) ∧
    ∀ U W, (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W →
      ∀ b : TransportCap.Cap Z.transport, b.c = κ.caps.c → b.Split X.record.q.η Ksh
        (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ))
        (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ))
  cutoff : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh
  /-- The chord comparison of the normals `N_ω` on the whole sphere. -/
  chord : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ ν : Sphere,
    let r := X.T.slab.length q (PhaseSlab.normal X.phase q θ - PhaseSlab.normal X.phase q ν)
    H⁻¹ * ‖(θ : Space) - ν‖ ≤ r ∧ r ≤ H * ‖(θ : Space) - ν‖
  /-- The section sums of `f_p` and its full spatial gradient. -/
  weights : ∀ (r : ℕ) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 X.S,
    eLpNorm (fun x => X.f r (t,x) θ) 2 (PhaseSlab.sectionArea X.phase t v θ) +
      eLpNorm (fun x => gradientLength X.T.slab (fun q => X.f r q θ) (t,x)) 2
        (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (H * X.e r)
  /-- The section sum of `∇_PN` and `∇_NN`. -/
  normals : ∀ (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 X.S,
    eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2 (PhaseSlab.sectionArea X.phase t v θ) +
      eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2
        (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (H * X.record.q.η)
  /-- The five lapse and coefficient norms. -/
  coefficients : coefficientSum X.T ≤ ENNReal.ofReal (H * X.record.q.η)

end Curvature.Aggregation.PrefixData
