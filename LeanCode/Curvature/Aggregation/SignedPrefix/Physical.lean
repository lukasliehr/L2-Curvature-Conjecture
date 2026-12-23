import Curvature.Aggregation.SignedPrefix.Cap
import Curvature.Aggregation.SignedPrefix.Exterior
import Curvature.Aggregation.SignedPrefix.Spectral
import Curvature.Optical.Buffer.AngularCap
import Curvature.Optical.PhaseSlab.CutWeights

/-!
# The common input for the physical error estimate

Definition `st:fm147-2:physical-data`. The fixed choices are the choices of a signed prefix, the
numbers of the angular tests at the upper diameter `d_in` and the witnesses of the exterior lemma at
`(K_e,R₀,R₁,B_q)`. They precede the product and all indices. A datum is a signed prefix at the size
`η = C₀Mϵ` on the branch `u = u₋` with an adapted frame, the exterior hypotheses of field (1) and
the tests of field (2). The last tests are required for `η ≤ η_sym`. The signed inequality is not
part of a datum.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Chart (Form Lin)
open Initial.Annulus (Parameters)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (CapChoices SliceFrame)
open Optical.Lapse.FixedExterior (AnnulusDatum Envelope ExteriorBounds ExteriorCutoff
  ExteriorPhase operator ratio)
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (OpticalSlab covE nabla covE_slice sliceVolume)
open Spectral (Datum)

/-! ### Fixed choices -/

/-- The numbers of the angular tests at the upper diameter `d_in`, the thresholds `h_*,η_*,c_{*,0}`,
the radius bound `c_F` and the constants of the symbols, of the weight of exponent zero and of the
partitioned bulk test of degree zero with exponent `-1`. -/
structure TestConstants where
  dIn : ℝ
  dIn_mem : dIn ∈ Ioc (0:ℝ) (1/4)
  h : ℝ
  h_pos : 0 < h
  η : ℝ
  η_pos : 0 < η
  c : ℝ
  c_pos : 0 < c
  cF : ℝ
  cF_pos : 0 < cF
  sym : ℝ
  wt : ℝ
  part : ℝ

namespace TestConstants

variable (t t' : TestConstants)

/-- `η_sym = min(η_*,1/64)`. -/
def ηsym : ℝ := min t.η (1/64)

/-- `C_phys^ang = max(1,2C_sym,2C_wt,C_part)`. -/
def phys : ℝ := max 1 (max (2 * t.sym) (max (2 * t.wt) t.part))

theorem ηsym_mem : t.ηsym ∈ Ioc (0:ℝ) (1/64) :=
  ⟨lt_min t.η_pos (by norm_num),min_le_right _ _⟩

theorem one_le_phys : 1 ≤ t.phys := le_max_left _ _

theorem le_phys : 2 * t.sym ≤ t.phys ∧ 2 * t.wt ≤ t.phys ∧ t.part ≤ t.phys :=
  ⟨(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

/-- The common minima of the thresholds and maxima of the bounds, for tests with several power
lists. -/
def common : TestConstants where
  dIn := min t.dIn t'.dIn
  dIn_mem := ⟨lt_min t.dIn_mem.1 t'.dIn_mem.1,(min_le_left _ _).trans t.dIn_mem.2⟩
  h := min t.h t'.h
  h_pos := lt_min t.h_pos t'.h_pos
  η := min t.η t'.η
  η_pos := lt_min t.η_pos t'.η_pos
  c := min t.c t'.c
  c_pos := lt_min t.c_pos t'.c_pos
  cF := min t.cF t'.cF
  cF_pos := lt_min t.cF_pos t'.cF_pos
  sym := max t.sym t'.sym
  wt := max t.wt t'.wt
  part := max t.part t'.part

theorem common_spec : (common t t').ηsym ≤ t.ηsym ∧ (common t t').ηsym ≤ t'.ηsym ∧
    t.phys ≤ (common t t').phys ∧ t'.phys ≤ (common t t').phys := by
  refine ⟨min_le_min_right _ (min_le_left _ _),min_le_min_right _ (min_le_right _ _),?_,?_⟩ <;>
    refine max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ ?_)) <;>
    simp [common]

end TestConstants

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The fixed choices of Definition `st:fm147-2:physical-data`. The number `K₀` of macrocaps, the
separation threshold `r_*`, the separation factor `c₀` and the aperture `c_*` are the ones of the
cap constants. The exterior cutoff is `1 - χ₀`. -/
structure PhysicalChoices (p : Parameters A) extends PrefixChoices p where
  tests : TestConstants
  diameter : caps.d₀ ≤ tests.dIn
  aperture : caps.c ≤ min tests.cF tests.c
  Ke : ℝ
  one_le_Ke : 1 ≤ Ke
  Bq : ℝ
  one_le_Bq : 1 ≤ Bq
  cutoff : ExteriorCutoff (normalEnd R₀) Bq R₁ toPrefixChoices.outer
  ηe : ℝ
  Ce : ℝ
  witness : ExteriorWitness Ke R₀ R₁ Bq ηe Ce

variable {p : Parameters A}

/-- The choices of a prefix, all admissible numbers of the tests and every `K_e ≥ 1` can be
completed by a cutoff bound and witnesses of the exterior lemma. -/
theorem exists_physicalChoices (C : PrefixChoices p) (t : TestConstants)
    (hd : C.caps.d₀ ≤ t.dIn) (hc : C.caps.c ≤ min t.cF t.c) {Ke : ℝ} (hK : 1 ≤ Ke) :
    ∃ D : PhysicalChoices p, D.toPrefixChoices = C ∧ D.tests = t ∧ D.Ke = Ke := by
  obtain ⟨B,hB,hq⟩ := C.exists_outer_bound
  obtain ⟨η₀,Ce,hw⟩ := exists_exteriorWitness hK C.one_le_R₀ C.lt_R₁ hB
  exact ⟨⟨C,t,hd,hc,Ke,hK,B,hB,hq,η₀,Ce,hw⟩,rfl,rfl,rfl⟩

/-- The choices of the angular record of `st:fd115-2:notation`, with the power list `{-3,…,3}`, the
threshold `r_*` and the upper diameter `d_in`. -/
def PhysicalChoices.capChoices (C : PhysicalChoices p) : CapChoices where
  powers := {-3,-2,-1,0,1,2,3}
  zero_mem := by simp
  neg_one_mem := by simp
  r := C.caps.r
  one_le_r := C.caps.one_le_r
  d₀ := C.tests.dIn
  d₀_mem := C.tests.dIn_mem

theorem PhysicalChoices.mem_powers (C : PhysicalChoices p) (a : ℝ) :
    a ∈ C.capChoices.powers ↔ ∃ n : ℤ, n ∈ Icc (-3) 3 ∧ (n : ℝ) = a := by
  simp only [capChoices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨-3,by simp⟩,⟨-2,by simp⟩,⟨-1,by simp⟩,⟨0,by simp⟩,⟨1,by simp⟩,⟨2,by simp⟩,⟨3,by simp⟩]
  · rintro ⟨n,⟨h1,h2⟩,rfl⟩
    interval_cases n <;> simp

/-! ### Norms and tests on a signed prefix -/

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The optical slab of the chosen phase. -/
def opticalSlab : OpticalSlab S Space := ⟨X.datum.pos,X.datum.slab,X.phase⟩

/-- `‖F‖_∞`, the supremum over the closed slab and all angles of a length. -/
def supNorm (_ : SignedPrefix C S η) (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space), ⨆ θ, F x θ

/-- `‖F‖_own`, the supremum of the `L²(dt dA_t)` norms over all angles and levels. -/
def ownNorm (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ, X.opticalSlab.ownNorm 2 θ fun x => F x θ

/-- `‖F‖_sec`, the supremum of the `L²(dA_t)` norms over all sections, also at both time caps. -/
def secNorm (F : ℝ × Space → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ, X.opticalSlab.secNorm 2 θ fun x => F x θ

/-- The spacetime differential `dc` at a fixed angle. -/
def dwave (x : ℝ × Space) (θ : Sphere) : Lin (ℝ × Space) ℝ :=
  diff (Time.Domain.closedInterval X.datum.pos) (fun q => X.wave q θ) x

/-- The form `(Y,Z) ↦ g_t(∇_Y N,Z)` of the slice derivative of the normal, zero on `T`. -/
def normalGrad (x : ℝ × Space) (θ : Sphere) : Form (ℝ × Space) :=
  (X.datum.slab.slice x).bilinearComp ((covE X.datum.slab x fun q => X.N q θ).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space))) (.snd ℝ ℝ Space)

/-- The bounds of field (2) with the constant `B`. The lengths are the observer length of `dc` and
the lengths of the full slice gradients of `b`, `N` and `f_r`. The cap bound holds for each centre
separately. -/
structure SymbolBounds (B : ℝ) : Prop where
  wave_le : X.supNorm (fun x θ => ‖X.wave x θ‖ₑ) + X.ownNorm (fun x θ => ‖X.wave x θ‖ₑ) +
    X.ownNorm (fun x θ => ‖Optical.PhaseSlab.size X.datum.slab x (one (X.dwave x θ))‖ₑ) ≤
      ENNReal.ofReal (B * η)
  gradients : X.secNorm (fun x θ => ‖X.opticalSlab.gradLength (fun q => X.b q θ) x‖ₑ) +
    X.secNorm (fun x θ => ‖Optical.PhaseSlab.size X.datum.slab x (two (X.normalGrad x θ))‖ₑ) ≤
      ENNReal.ofReal (B * η)
  weight : ∀ r : ℕ, X.supNorm (fun x θ => ‖X.f r x θ‖ₑ) +
    X.secNorm (fun x θ => ‖X.opticalSlab.gradLength (fun q => X.f r q θ) x‖ₑ) ≤
      ENNReal.ofReal (B * X.e r)
  caps : ∀ (j r : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((X.system j).cell ((X.system j).Ω k)) h →
      ∀ ν ∈ (X.system j).centres ((X.system j).Ω k),
        eLpNorm (X.V j r h ν) 2 X.dV ≤ ENNReal.ofReal (B * X.e r * (X.system j).γ h ν)

variable {X}

/-- A larger constant is allowed. -/
theorem SymbolBounds.mono {B B' : ℝ} (h : X.SymbolBounds B) (hB : B ≤ B') : X.SymbolBounds B' := by
  have h0 := X.size.1.le
  refine ⟨h.wave_le.trans (ENNReal.ofReal_le_ofReal ?_),
    h.gradients.trans (ENNReal.ofReal_le_ofReal ?_),
    fun r => (h.weight r).trans (ENNReal.ofReal_le_ofReal ?_),
    fun j r k f hf ν hν => (h.caps j r k f hf ν hν).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
  · gcongr
  · have := (X.e_pos r).le
    gcongr
  · have := (X.e_pos r).le
    have := (X.system j).γ_nonneg f ν
    gcongr

variable (X)

/-- The area of a section in the transported labels `y` has a density between `K⁻¹` and `K`. -/
theorem area_density {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) (θ : Sphere) :
    let a := X.charts.chart θ
    X.area t v θ = ((volume : Measure TransportCap.Plane).withDensity fun y =>
      ENNReal.ofReal (a.areaDensity t (v,y))).map (fun y => a.x t (v,y)) ∧
    ∀ y, C.K⁻¹ ≤ a.areaDensity t (v,y) ∧ a.areaDensity t (v,y) ≤ C.K :=
  ⟨(TransportCap.area_phase X.phase (mem_univ θ) t v).symm.trans
    ((X.charts.chart θ).area_eq (TransportCap.of_phase X.phase (mem_univ θ)) ht v),
    fun y => (X.charts.chart θ).areaDensity_bounds C.one_le_K ht (v,y)⟩

end SignedPrefix

/-- The entries `w_{ikl} = g_t(∇_{E_i}E_k,E_l)` of the slice connection in an adapted frame. -/
def frameEntry {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D) (i k l : Fin 3)
    (x : ℝ × Space) : ℝ := D.slice x (covE D x (F.E k) ((0:ℝ),F.E i x)) (F.E l x)

/-- The connection in the entries is the Levi-Civita connection of `g_t`, up to both time faces. -/
theorem frameEntry_eq {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D)
    (i k l : Fin 3) {x : ℝ × Space} (hx : x.1 ∈ J.carrier) : frameEntry F i k l x =
      D.slice x (nabla D hx (fun y => F.E k (x.1,y)) x.2 (F.E i x)) (F.E l x) := by
  rw [frameEntry,covE_slice D hx (F.smooth k)]

/-! ### The datum -/

/-- Definition `st:fm147-2:physical-data` on `[0,S] × ℝ³` at the size `η = C₀Mϵ`. -/
structure PhysicalData (C : PhysicalChoices p) (S η : ℝ) extends
    SignedPrefix C.toPrefixChoices S η where
  M : ℝ
  C₀ : ℝ
  ϵ : ℝ
  one_le_M : 1 ≤ M
  one_le_C₀ : 1 ≤ C₀
  ϵ_pos : 0 < ϵ
  η_eq : η = C₀ * M * ϵ
  branch_eq : branch = minus
  frame : SliceFrame datum.slab
  input_le : toSignedPrefix.inputSize ≤ ϵ
  /-- Field (1). The exterior sequence and the hypotheses of the exterior lemma at `K_e`. -/
  E : ℤ → ℝ
  envelope : Envelope C.R₀ (C.Ke * η) E
  exterior : ExteriorBounds datum.slab (normalEnd C.R₀) (datum.u minus) C.Ke C.R₀ E
  /-- Field (2). The number `h_br`, the reflection, the connection and the symbol tests. -/
  distortion : ℝ
  distortion_le : distortion ≤ C.tests.h
  reflection : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    datum.u minus (t,x,θ) = -datum.u plus (t,x,-θ)
  connection : ∀ i k l : Fin 3, ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => frameEntry frame i k l (t,x)) 2 (sliceVolume datum.slab t) +
      eLpNorm (fun x => datum.slab.length (t,x) (datum.slab.grad (t,x) (frameEntry frame i k l))) 2
        (sliceVolume datum.slab t) ≤ ENNReal.ofReal η
  bounds : η ≤ C.tests.ηsym → toSignedPrefix.SymbolBounds C.tests.phys

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

/-- The chosen phase is `u₋`. -/
theorem phase_eq (x : ℝ × Space) (θ : Sphere) :
    D.phase.u (x.1,x.2,θ) = D.datum.u minus (x.1,x.2,θ) := by
  rw [SignedPrefix.phase,D.branch_eq]
  exact increasing_minus D.datum (x.1,x.2,θ)

/-- By the reflection both increasing phases of the ordered pair are `u₋`. -/
theorem both_branches (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    (increasing D.datum σ).u (t,x,θ) = D.datum.u minus (t,x,θ) := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · exact (increasing_plus D.datum _).trans (D.reflection t ht x θ).symm
  · exact increasing_minus D.datum _

/-- The wave coefficient of the prefix is `c = □u₋ = -b⁻¹τ`. -/
theorem wave_minus {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    D.wave x θ = Curvature.Optical.SlabCalculus.box D.datum.slab
      (fun q => D.datum.u minus (q.1,q.2,θ)) x ∧ D.wave x θ = -((D.b x θ)⁻¹ * D.tau x θ) := by
  refine ⟨?_,D.wave_eq hx θ⟩
  have h : D.phase.phase θ = fun q => D.datum.u minus (q.1,q.2,θ) :=
    funext fun q => D.phase_eq q θ
  rw [SignedPrefix.wave,h]

/-- `0 ≤ ε ≤ ϵ ≤ η ≤ 1/64`. -/
theorem sizes : 0 ≤ D.inputSize ∧ D.inputSize ≤ D.ϵ ∧ D.ϵ ≤ η ∧ 0 < η ∧ η ≤ 1/64 := by
  refine ⟨ENNReal.toReal_nonneg,D.input_le,?_,D.size.1,D.size.2⟩
  have h1 : 1 ≤ D.C₀ * D.M := one_le_mul_of_one_le_of_one_le D.one_le_C₀ D.one_le_M
  have h2 := mul_le_mul_of_nonneg_right h1 D.ϵ_pos.le
  rwa [one_mul,← D.η_eq] at h2

/-- The phase `u₋` satisfies the hypotheses of the exterior lemma on `|x| > R₀`. -/
theorem exteriorPhase :
    ExteriorPhase D.datum.slab (normalEnd C.R₀) (D.datum.u minus) C.R₀ where
  chart := normalEnd_atlas _
  range := rfl
  smooth := (jointOn_of_param (J := Time.Domain.closedInterval D.datum.pos)
    (D.datum.smooth minus)).mono fun _ h => ⟨h.1,mem_univ _⟩
  equation _ hx _ θ := (D.ordered_pair hx θ).1.1
  positive _ hx _ θ := (D.ordered_pair hx θ).1.2

/-- Below its own threshold the exterior lemma applies to the cutoff `1 - χ₀` with the fixed
witnesses, on every slice and on the slab, for all exponents and for scalars and vectors. -/
theorem exterior_estimate (hη : η ≤ C.ηe) (m : ℕ) {r : ℕ} (hr : r ≤ 1) {s₀ s₁ : ℝ}
    {h : Space → ℂ} (d : AnnulusDatum s₀ s₁ h) :
    (∀ t ∈ Icc 0 S, eLpNorm (fun x => Optical.PhaseSlab.size D.datum.slab (t,x)
      (operator D.datum.slab (D.datum.u minus) C.outer m r h (t,x))) 2
        (sliceVolume D.datum.slab t) ≤ ENNReal.ofReal (C.Ce * η * ratio^m) * eLpNorm h 2 volume) ∧
    eLpNorm (fun x => Optical.PhaseSlab.size D.datum.slab x
      (operator D.datum.slab (D.datum.u minus) C.outer m r h x)) 2 D.dV₀ ≤
        ENNReal.ofReal (C.Ce * η * ratio^m) * eLpNorm h 2 volume :=
  C.witness.bound D.datum.pos D.datum.le_one D.exteriorPhase D.size.1
    (le_min (D.size.2.trans_eq (by norm_num [ratio])) hη) D.envelope D.exterior C.cutoff m hr d

end PhysicalData

end Curvature.Aggregation
