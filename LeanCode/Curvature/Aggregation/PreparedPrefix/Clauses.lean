import Curvature.Aggregation.PrefixHeat.SignedTransfer
import Curvature.Aggregation.PreparedPrefix.Completion
import Curvature.Aggregation.PreparedPrefix.Parameters

/-!
# The common objects of a prepared selected prefix

Definition `st:zp-s147:prefix-fields`, its assertions on the objects of the fields (1) and (4). Both
signed prefixes of an input have its selected cap with the glued seed, its product with the ordered
phases, its projections and its cap systems. On the closed slab the increasing phases `u₋` and
`-u₊(t,x,-ω)` agree, so `b,N,L,τ,c,e_p,f_p`, the sections and all measures of both prefixes are
those of `u₋`. The two orders of a pair, the interval of the levels, the requirements on single
angles and caps, the sign of the scalar `b⁻¹τ` and the common bound `B` follow.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SamePhase)
open Optical.NormalData (Event Sign minus plus)
open Optical.PhaseSlab (face sectionArea slabVolume sliceVolume)
open PrefixData (Choices Input normalTurnLength screenTurnLength slots)
open Spectral (Datum annulus)
open Strategy.Provisional (planeCoordinates zero_time)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {b : PrefixData.CapBounds} {C : Choices p b} {μ : Multipliers C.low} {ε : ℝ}
    {X : Input.{u} C μ ε}

/-! ### The signed prefixes of an input -/

namespace PrefixData.Base.Selects

variable {σ : Sign} {Z : SignedPrefix C.signed X.S X.record.q.η} (h : X.Selects σ Z)
include h

/-- The signed prefix has the selected cap `(O,g_in,q k_in)` with its glued seed, the product with
the ordered pair of phases, the branch `σ`, the cap systems and the projection bases of the
input. -/
theorem objects : (Z.q = X.record.datum.s ∧ Z.cap = X.record.datum.D ∧
      Z.signedCap = X.record.datum.input ∧ ∀ z, Z.U z = X.record.datum.U z) ∧
    (Z.datum = X.T ∧ Z.branch = σ ∧ Z.system = C.cap.system) ∧
    ∀ θ, Z.charts.basis θ = X.plane minus θ := by
  obtain ⟨Λ,hΛ,L,-,hZ⟩ := h
  have h₁ : Z.signedCap = X.record.datum.input := by
    rw [SignedPrefix.signedCap,hZ.cap,hZ.sign]
  have key : ∀ (I J : CutoffInput p) (hI : I.d.η.toReal ≤ C.signed.preparation.threshold)
      (hJ : J.d.η.toReal ≤ C.signed.preparation.threshold), I = J →
        ∀ z, C.signed.preparation.U I hI z = C.signed.preparation.U J hJ z := by
    rintro I _ _ _ rfl _
    rfl
  exact ⟨⟨hZ.sign,hZ.cap,h₁,key _ _ _ _ h₁⟩,⟨hZ.datum,hZ.branch,hZ.system⟩,hZ.basis⟩

/-- The phase of the prefix has the values of `u₋` on the closed slab. -/
theorem same : SamePhase Z.phase X.phase := by
  obtain ⟨Λ,hΛ,L,-,hZ⟩ := h
  exact hZ.same

/-- The increasing phase is `u₋(t,x,ω)` for the minus sign and `-u₊(t,x,-ω)` for the plus sign. Both
are equal to `u₋` on the closed slab. -/
theorem branch_phase (q : Event) (θ : Sphere) :
    (σ = minus → Z.phase.phase θ q = X.T.u minus (q.1,q.2,θ)) ∧
    (σ = plus → Z.phase.phase θ q = -X.T.u plus (q.1,q.2,-θ)) ∧
    (q.1 ∈ Icc 0 X.S → Z.phase.phase θ q = X.T.u minus (q.1,q.2,θ)) := by
  have h₀ := h.same
  obtain ⟨-,⟨h₁,h₂,-⟩,-⟩ := h.objects
  refine ⟨fun e => ?_,fun e => ?_,fun hq =>
    (h₀.phase q.1 hq q.2 θ).trans (X.frame_fields hq θ).1.1⟩
  · exact (congrArg (fun s => (increasing Z.datum s).u (q.1,q.2,θ)) (h₂.trans e)).trans
      ((increasing_minus Z.datum _).trans (by rw [h₁]))
  · exact (congrArg (fun s => (increasing Z.datum s).u (q.1,q.2,θ)) (h₂.trans e)).trans
      ((increasing_plus Z.datum _).trans (by rw [h₁]))

/-- The transported charts `(v,y)` start from the glued seed and the original projections. At time
zero `v = U(x,ω)`, and `y` are the coordinates of the projection of `x` to `ω^⊥`. -/
theorem chart_start (θ : Sphere) (x : Space) :
    Z.phase.phase θ (0,x) = X.record.datum.U (x,θ) ∧
      (Z.charts.chart θ).y 0 x = planeCoordinates (X.plane minus θ) x := by
  have h₀ : (0:ℝ) ∈ Icc 0 X.S := zero_time X.T
  refine ⟨((h.branch_phase (0,x) θ).2.2 h₀).trans (X.caps x θ).1,?_⟩
  obtain ⟨Λ,hΛ,L,hL,hZ⟩ := h
  set w := (L.graph minus θ 0).symm x with hw
  have h₁ : (Z.charts.chart θ).x 0 (-w.1,w.2) = x := by
    rw [hZ.graph θ 0 h₀,neg_neg]
    exact (L.graph minus θ 0).apply_symm_apply x
  have h₂ : (Z.charts.chart θ).y 0 x = w.2 := by
    have h₃ := (Z.charts.chart θ).right 0 h₀ (-w.1,w.2)
    rwa [h₁] at h₃
  rw [h₂,hw,L.graph_symm minus θ 0 h₀ x,hΛ.back_zero,hL]
  rfl

/-- The transported charts are determined by the input. The charts of the prefixes of both branches
agree at all times of the closed slab, since the rays and their initial projections are the
same. -/
theorem charts_eq {τ : Sign} {Z' : SignedPrefix C.signed X.S X.record.q.η} (h' : X.Selects τ Z')
    (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 X.S) :
    (Z.charts.chart θ).x t = (Z'.charts.chart θ).x t ∧
      (Z.charts.chart θ).y t = (Z'.charts.chart θ).y t := by
  have key : (Z.charts.chart θ).x t = (Z'.charts.chart θ).x t := by
    obtain ⟨Λ,hΛ,L,hL,hZ⟩ := h
    obtain ⟨Λ',hΛ',L',hL',hZ'⟩ := h'
    have hb (x : Space) : hΛ'.back minus θ (t,x) = hΛ.back minus θ (t,x) := by
      have h₁ : hΛ.flow minus θ (t,hΛ.back minus θ (t,x)) =
          hΛ'.flow minus θ (t,hΛ.back minus θ (t,x)) :=
        (hΛ'.isFlow minus θ).unique (hΛ.back minus θ (t,x))
          (fun s => hΛ.flow minus θ (s,hΛ.back minus θ (t,x))) ((hΛ.isFlow minus θ).initial _)
          ((hΛ.isFlow minus θ).solution _) ht
      have h₂ := (hΛ'.isFlow minus θ).left t ht (hΛ.back minus θ (t,x))
      rwa [← h₁,(hΛ.isFlow minus θ).right t ht] at h₂
    have hs (x : Space) : (L'.graph minus θ t).symm x = (L.graph minus θ t).symm x := by
      rw [L'.graph_symm minus θ t ht,L.graph_symm minus θ t ht,hb,hL',hL]
    funext z
    rw [hZ.graph θ t ht,hZ'.graph θ t ht,
      ← (L'.graph minus θ t).apply_symm_apply (L.graph minus θ t (-z.1,z.2)),hs,
      (L.graph minus θ t).symm_apply_apply]
  refine ⟨key,funext fun x => ?_⟩
  have h₁ := (Z.charts.chart θ).left t ht x
  rw [key] at h₁
  have h₂ := (Z'.charts.chart θ).right t ht (Z.phase.phase θ (t,x),(Z.charts.chart θ).y t x)
  rw [h₁] at h₂
  exact h₂.symm

/-- The notation of both fields at a point of the closed slab. The frame `b,N,L` is that of `u₋`,
`τ` is the trace of `χ(Y,Z) = 𝐠(𝐃_Y L,Z)` over the sections, `c = □u = -b⁻¹τ`, `e_p = ηκ^p` and
`f_p = χ₀τβ^p` with `β = b-1`, `κ = 1/64` and `β⁰ = 1`. -/
theorem scalars {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    (Z.b q θ = X.phase.b q θ ∧ Z.phase.N q θ = X.phase.N q θ ∧ Z.L q θ = X.phase.L q θ) ∧
    (Z.phase.jet q θ = X.phase.jet q θ ∧
      Z.tau q θ = trace (X.T.slab.metric q) (X.phase.jet q θ).chi) ∧
    (Z.wave q θ = X.wave q θ ∧ Z.wave q θ = -((Z.b q θ)⁻¹ * Z.tau q θ)) ∧
    ∀ r : ℕ, (Z.e r = X.record.q.η * (1/64) ^ r ∧ Z.e r = X.e r) ∧
      Z.f r q θ = C.χ₀ q.2 * Z.tau q θ * (Z.b q θ - 1) ^ r ∧ Z.f r q θ = X.f r q θ := by
  have hS := h.same
  obtain ⟨Λ,hΛ,L,-,hZ⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := hZ.symbols hq θ
  have h₄ : Z.wave q θ = X.wave q θ := (Z.wave_eq hq θ).trans
    ((congrArg₂ (fun b t : ℝ => -(b⁻¹ * t)) h₁ h₂).trans (X.wave_eq hq θ).1.symm)
  exact ⟨⟨h₁,hS.N hq θ,hS.L hq θ⟩,⟨hS.jet hq θ,h₂⟩,⟨h₄,Z.wave_eq hq θ⟩,
    fun r => ⟨⟨rfl,rfl⟩,rfl,h₃ r⟩⟩

/-- The measures of both fields. The volumes `dμ_t` and `dV = n dt dμ_t`, the areas of the sections
`P_{t,v,ω}` and the measures `dt dA_t` on the faces `H_{v,ω}` are those of `u₋` on the product of
the input, also at both time faces. -/
theorem measures : (∀ t, Z.sliceMeasure t = sliceVolume X.T.slab t) ∧ Z.dV = slabVolume X.T.slab ∧
    (∀ t ∈ Icc 0 X.S, ∀ v θ, Z.area t v θ = sectionArea X.phase t v θ) ∧
    ∀ v θ, Z.faceMeasure v θ = face X.phase v θ := by
  obtain ⟨Λ,hΛ,L,-,hZ⟩ := h
  refine ⟨fun t => ?_,?_,fun t ht => hZ.area_eq ht,hZ.face_eq⟩
  · rw [SignedPrefix.sliceMeasure,hZ.datum]
  · rw [SignedPrefix.dV,hZ.datum]

end PrefixData.Base.Selects

/-! ### The estimates with one constant -/

/-- The tests with one bound `B ≥ 1` in place of the constants of the shear, the torsion, the
symbols, the fixed-time and the ray estimates. The weights `C_a`, the bases `B₀,C₁,K_ray` and all
thresholds are kept. -/
def AngularTests.withBound (T : AngularTests) {B : ℝ} (hB : 1 ≤ B) : AngularTests :=
  { T with
    shear := B
    shear_pos := one_pos.trans_le hB
    half := B
    one_le_half := hB
    sym := B
    sym_pos := one_pos.trans_le hB
    fixed := B
    fixed_pos := one_pos.trans_le hB
    ray := B
    ray_pos := one_pos.trans_le hB }

/-- The angular estimates hold with a common upper bound of these five constants. -/
theorem SectorDatum.Estimates.withBound {C : OpticalChoices p} {S η h : ℝ}
    {X : SignedPrefix C.toPrefixChoices S η} {D : SectorDatum C X h} {T : AngularTests}
    (H : D.Estimates T) {B : ℝ} (hB : 1 ≤ B) (hT : T.shear ≤ B ∧ T.half ≤ B ∧ T.sym ≤ B ∧
      T.fixed ≤ B ∧ T.ray ≤ B) : D.Estimates (T.withBound hB) where
  admits := H.admits
  chart := H.chart
  size := H.size
  shear := H.shear.mono X.size.1.le hT.1
  heat j := PrefixData.heat_mono (K := D.record (T.withBound hB) j) (H.heat j) hT.2.1
  symbols j := PrefixData.symbols_mono (K := D.record (T.withBound hB) j) (H.symbols j) hT.2.2.1
    fun _ _ => le_rfl
  fixed j := (H.fixed j).enlarge hT.2.2.2.1
  rays j := (H.rays j).enlarge hT.2.2.2.2 le_rfl

/-! ### The fields of a preparation -/

namespace PrefixFields

variable {E : FieldChoices C} {B : ℝ} (F : PrefixFields E X B)
include F

/-- The numbers of the datum. `C_prep ≥ 2`, `C₀ ≥ max{16,C_prep}`, `M ≥ 1` and `ε > 0`, the size is
`η = C₀Mε` with `0 < η ≤ η₀ ≤ 1/64`, and the bound `B` is at least one. -/
theorem numbers : (2 ≤ C.low.Cprep ∧ max 16 C.low.Cprep ≤ μ.C₀ ∧ 1 ≤ μ.M ∧ 0 < ε) ∧
    X.record.q.η = μ.C₀ * μ.M * ε ∧ X.record.q.η ∈ Ioc 0 E.prepared.η₀ ∧
      E.prepared.η₀ ≤ 1/64 ∧ 1 ≤ B := by
  obtain ⟨-,-,-,-,-,-,h₁,h₂,h₃⟩ := X.numbers
  obtain ⟨-,-,-,h₄,h₅,-⟩ := (F.selects minus).numbers
  exact ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,(F.domain minus).sizes.1,E.prepared.η₀_spec.2.1,F.bound.one_le⟩

/-- Field (1), the common interval of the levels. The closed interval of each branch has a length at
most `B`. It contains the supports of `f_p` and `Lf_p` for both branches and all `p`, in the level
variable `u_ω` of every angle, so in the own variables of both positions of a pair. -/
theorem levels (σ τ : Sign) : (F.domain σ).lo ≤ (F.domain σ).hi ∧
    (F.domain σ).hi - (F.domain σ).lo ≤ B ∧
    ∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 X.S → ∀ θ,
      (F.signed τ).phase.phase θ q ∉ Icc (F.domain σ).lo (F.domain σ).hi →
        (F.signed τ).f r q θ = 0 ∧ diff (E := Space) (F.signed τ).time
          (fun q => (F.signed τ).f r q θ) q ((F.signed τ).L q θ) = 0 := by
  have h := (F.domain σ).products.interval
  have I : (F.signed τ).LabelInterval (F.domain σ).lo (F.domain σ).hi := ⟨h.le,fun r q hq θ hθ => by
    rw [((F.selects τ).branch_phase q θ).2.2 hq,← ((F.selects σ).branch_phase q θ).2.2 hq] at hθ
    exact (((F.selects τ).scalars hq θ).2.2.2 r).2.2.trans
      ((((F.selects σ).scalars hq θ).2.2.2 r).2.2.symm.trans (h.off r q hq θ hθ))⟩
  refine ⟨h.le,((F.domain σ).products.length.trans_eq E.prepared.length_eq).trans
    F.bound.products.1,fun r q hq θ hθ => ⟨I.off r q hq θ hθ,?_⟩⟩
  rw [I.diff_off r θ hq hθ]
  rfl

/-- Field (1), the orders of a pair. For all `p,j`, macrocaps, data `h₀` and ordered pairs of
separated centres the datum of the pair has the same signed prefix, and its spectral measure is the
product of the two annular cap restrictions of `dξ`. The opposite order belongs to the same fields
and exchanges the masses and the restricted measures. -/
theorem orders (σ : Sign) (o : PairChoice (F.signed σ)) :
    let P := (F.domain σ).pairDatum o
    (P.X = F.signed σ ∧ P.pair = o) ∧
    P.frequencies =
      (volume.restrict (o.annularCap 0)).prod (volume.restrict (o.annularCap 1)) ∧
    (F.domain σ).pairDatum o.swap = P.swap ∧ (∀ m, P.swap.γ m = P.γ m.rev) ∧
      P.swap.frequencies = P.frequencies.map Prod.swap :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,fun _ => rfl,Measure.prod_swap.symm⟩

/-- Field (1), the requirements on single angles and caps. The bounds on all sections, the
fixed-time and ray estimates for all centres of the partitions and the individual requirements on
all caps do not use a pair, so they also hold if the separated set is empty. -/
theorem individual (σ : Sign) :
    (∀ t ∈ Icc 0 X.S, ∀ (v : ℝ) (θ : Sphere),
      eLpNorm (fun x => screenTurnLength (F.signed σ).phase θ (t,x)) 2
          ((F.signed σ).area t v θ) +
        eLpNorm (fun x => normalTurnLength (F.signed σ).phase θ (t,x)) 2
          ((F.signed σ).area t v θ) ≤ ENNReal.ofReal (E.prepared.Kf * X.record.q.η)) ∧
    (∀ (j : ℕ) (ν : Sphere), ν ∈ ((F.signed σ).system j).Γ → ∀ f : Space → ℂ,
      Datum (annulus (2 ^ j)) f →
        let T := E.prepared.tests
        let K := (F.domain σ).sectors.record T j
        let G := K.systemFamily ((F.signed σ).system j) ν f
        K.FixedBounds T.fixed T.B₀ ν G (((F.signed σ).system j).γ f ν) ∧
          K.RayBounds T.ray T.C₁ T.Kr ν G (((F.signed σ).system j).γ f ν)) ∧
    ∀ s : CapChoice (F.signed σ), CapBounds E.prepared.products (F.domain σ).products.interval
      (F.domain σ).products.compared (F.domain σ).products.cutoff
        (fun q θ => slots ((F.domain σ).sectors.inner q θ))
        (fun q θ => slots ((F.domain σ).sectors.rest q θ)) s := by
  refine ⟨(F.domain σ).single.sections,fun j ν hν f hf => ?_,(F.domain σ).products.caps⟩
  have h := (F.domain σ).angular.system j hν hf
  exact ⟨h.1.1,h.2⟩

/-- Field (4). The physical input is a datum at `(M,C₀,ε)` with the branch `u₋` on the original
ordered pair. Its cap, transported charts and spectral partitions are those of the signed prefix of
field (1), which is prepared, its adapted frame and `h_br` are those of the angular fields, and the
constants of its tests and its exterior witnesses are those of the choices of field (1). -/
theorem physical_spec : (F.physical.M = μ.M ∧ F.physical.C₀ = μ.C₀ ∧ F.physical.ϵ = ε) ∧
    (F.physical.branch = minus ∧ F.physical.datum = X.T ∧ F.physical.toSignedPrefix =
      F.signed minus ∧ X.Selects minus F.physical.toSignedPrefix ∧
        IsPrepared E.prepared F.physical.toSignedPrefix) ∧
    (F.physical.frame.E = (F.domain minus).frame.E ∧
      F.physical.distortion = (F.domain minus).h) ∧
    (E.physical.toPrefixChoices = E.prepared.toPrefixChoices ∧
      E.physical.tests.sym = E.prepared.tests.sym ∧
      E.physical.tests.wt = E.prepared.tests.weight 0 ∧
      E.physical.tests.part = E.prepared.tests.fixed) ∧
    E.physical.Ke = E.prepared.Ke ∧ E.physical.Bq = E.prepared.Bq ∧
      E.physical.ηe = E.prepared.ηext ∧ E.physical.Ce = E.prepared.CE := by
  have h : X.Selects minus F.physical.toSignedPrefix := F.prefix_eq ▸ F.selects minus
  exact ⟨F.numbers_eq,⟨F.physical.branch_eq,h.objects.2.1.1,F.prefix_eq,h,
    F.prefix_eq ▸ ⟨F.domain minus⟩⟩,⟨F.frame_eq,F.distortion_eq⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- In both fields the cutoffs are `χ = ι = χ₀`. The scalar `b⁻¹τ` of the angular records has the
opposite sign to `c = □u`, which is the same scalar in the field (4) and on both branches. -/
theorem angular_sign (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    (E.prepared.assembly.ι = C.χ₀ ∧ E.prepared.χ₀ = C.χ₀ ∧ E.physical.χ₀ = C.χ₀) ∧
    PhaseSlab.amplitude (F.domain σ).sectors.input.buffer.phase q θ =
      ((F.signed σ).b q θ)⁻¹ * (F.signed σ).tau q θ ∧
    ((F.signed σ).b q θ)⁻¹ * (F.signed σ).tau q θ = -(F.signed σ).wave q θ ∧
    (F.signed σ).wave q θ = X.wave q θ ∧ F.physical.wave q θ = X.wave q θ := by
  have h₁ := ((F.selects σ).scalars hq θ).2.2.1
  have h₂ : ((F.signed σ).b q θ)⁻¹ * (F.signed σ).tau q θ = -(F.signed σ).wave q θ := by
    rw [h₁.2,neg_neg]
  exact ⟨⟨E.common.2.1.2.2.1,rfl,rfl⟩,((F.domain σ).sectors.amplitude hq θ).1.trans h₂.symm,h₂,
    h₁.1,(F.physical_spec.2.1.2.2.2.1.scalars hq θ).2.2.1.1⟩

/-- The bound `B` in the estimates of both fields. On both branches the angular estimates hold with
`B` in place of the constants of the shear, the torsion, the symbols, the fixed-time and the ray
estimates. The symbol and cap tests of the physical input hold with `B`. -/
theorem common_bound : (∀ σ, (F.domain σ).sectors.Estimates
      (E.prepared.tests.withBound F.bound.one_le)) ∧
    F.physical.toSignedPrefix.SymbolBounds B :=
  ⟨fun σ => (F.domain σ).angular.withBound F.bound.one_le F.bound.angular,
    (F.physical.bounds (((F.domain minus).size).trans E.prepared.physical_spec.1)).mono
      F.bound.physical⟩

end PrefixFields

end Curvature.Aggregation
