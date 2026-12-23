import Curvature.Aggregation.PrefixData.Magnitudes
import Curvature.Aggregation.PrefixHeat.Transfer
import Curvature.FIO.Face.PrefixNorms

/-!
# The signed prefixes formed from a product

For Lemma `st:fd147-3:cut-heat`, step 2. A signed prefix formed from the product X with any caps and
either branch has the values of `u_-` on the closed slab. Its faces, section areas, coefficients,
lengths and symbols `f_r` are those of `u_-`. Hence the own face norms of the coefficients of `u_-`
give the angular hypotheses of `st:p1-source:derivative` at every angle. The energies of `χ` and
`ν₀` bound `χ(0)` in `L⁴(dA₀)` and `d_Pν₀` in `L²(dt dA_t)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData.Base.IsSigned

open Angular (Space Sphere)
open FIO.Face (AngleBounds turnLength)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength SameValues SamePhase)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C μ ε}
    {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h} {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants}
    {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
include hZ

/-- The phase of the signed prefix has the values of `u_-` on the closed slab. -/
theorem same : SamePhase Z.phase X.phase := by
  have hT := hZ.datum
  clear hZ
  obtain ⟨q,D,h₀,T,h₁,h₂,h₃,b,a,h₄,h₅,s'⟩ := Z
  change T = X.T at hT
  subst hT
  exact X.same_phase b

/-- The faces with `dt dA_t` are those of `u_-`. -/
theorem face_eq (v : ℝ) (θ : Sphere) : Z.faceMeasure v θ = PhaseSlab.face X.phase v θ := by
  have hT := hZ.datum
  clear hZ
  obtain ⟨q,D,h₀,T,h₁,h₂,h₃,b,a,h₄,h₅,s'⟩ := Z
  change T = X.T at hT
  subst hT
  exact agree_face (P := increasing X.T b) (Q := X.phase) (θ := θ) (ν := θ)
    (fun q hq => (X.same_phase b).phase q.1 hq q.2 θ) v

/-- The section areas are those of `u_-`. -/
theorem area_eq {t : ℝ} (ht : t ∈ Icc 0 X.S) (v : ℝ) (θ : Sphere) :
    Z.area t v θ = PhaseSlab.sectionArea X.phase t v θ := by
  have hT := hZ.datum
  clear hZ
  obtain ⟨q,D,h₀,T,h₁,h₂,h₃,b,a,h₄,h₅,s'⟩ := Z
  change T = X.T at hT
  subst hT
  exact agree_area (P := increasing X.T b) (Q := X.phase) (θ := θ) (ν := θ)
    (fun q hq => (X.same_phase b).phase q.1 hq q.2 θ) ht v

section Point
variable {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere)
include hq

/-- The null lapse, the expansion and the symbols `f_r` are those of `u_-`. -/
theorem symbols : Z.b q θ = X.phase.b q θ ∧ Z.tau q θ = PhaseSlab.tau X.phase q θ ∧
    ∀ r, Z.f r q θ = X.f r q θ := by
  have h₁ : Z.b q θ = X.phase.b q θ := hZ.same.b hq θ
  have h₂ : Z.tau q θ = PhaseSlab.tau X.phase q θ := hZ.same.tau hq θ
  refine ⟨h₁,h₂,fun r => ?_⟩
  change C.χ₀ q.2 * Z.tau q θ * (Z.b q θ - 1) ^ r = _
  rw [h₁,h₂]
  rfl

theorem length_eq (m : OrdinaryLength) :
    ordinaryLength Z.phase θ m q = ordinaryLength X.phase θ m q :=
  hZ.same.ordinaryLength hq θ m

/-- The lengths `|∇_NN|` agree. -/
theorem turn_eq : turnLength Z.phase θ q = turnLength X.phase θ q := by
  have hS := hZ.same
  have hn : SameValues (Time.Domain.closedInterval X.T.pos)
      (fun q => PhaseSlab.normal Z.phase q θ) fun q => PhaseSlab.normal X.phase q θ :=
    fun q hq => congrArg Prod.snd (hS.N hq θ)
  have hq' : PhaseSlab.normal Z.phase q θ = PhaseSlab.normal X.phase q θ := hn q hq
  have h₁ : Canonical.alpha Z.phase q θ = Canonical.alpha X.phase q θ := by
    change PhaseSlab.covE Z.datum.slab q (fun q => PhaseSlab.normal Z.phase q θ)
      ((0:ℝ),PhaseSlab.normal Z.phase q θ) = PhaseSlab.covE X.T.slab q
        (fun q => PhaseSlab.normal X.phase q θ) ((0:ℝ),PhaseSlab.normal X.phase q θ)
    rw [hS.slab.covE hq hn,hq']
  rw [turnLength,turnLength,h₁]
  exact hS.slab.length hq _

end Point

/-- Functions with the same values on the closed slab have the own norms of `u_-` on every face. -/
theorem norm_eq {m m' : Event → ℝ} (hm : ∀ q : Event, q.1 ∈ Icc 0 X.S → m q = m' q)
    (q : ℝ≥0∞) (v : ℝ) (θ : Sphere) :
    eLpNorm m q (Z.faceMeasure v θ) = eLpNorm m' q (PhaseSlab.face X.phase v θ) := by
  rw [hZ.face_eq v θ]
  refine eLpNorm_congr_ae ?_
  filter_upwards [PhaseSlab.face_ae X.phase (mem_univ θ) v] with q hq
  exact hm q hq.1

/-- The norms in `dt dA_t` are at most twice those in `n dt dA_t`. -/
theorem norm_le {m m' : Event → ℝ} (hm : ∀ q : Event, q.1 ∈ Icc 0 X.S → m q = m' q)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) (v : ℝ) (θ : Sphere) :
    eLpNorm m q (Z.faceMeasure v θ) ≤ 2 * eLpNorm m' q (faceMeasure X.T minus θ (-v) X.S) := by
  rw [hZ.norm_eq hm q v θ,(signed_levels X.T θ v).1]
  exact eLpNorm_own_le h minus θ (-v) m' hq hq'

/-- The own face norms of the coefficients of `u_-` give the angular hypotheses of
`st:p1-source:derivative` at every angle. -/
theorem angles {K₀ : ℝ} (ht : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ,
      |PhaseSlab.tau X.phase q θ| ≤ K₀ * X.record.q.η)
    (hM : ∀ (i : Fin 9) (q : ℝ≥0∞), 2 ≤ q → q ≤ 6 →
      ownNorm X.T univ q (fun p θ => coefficientLength X.phase θ i p) ≤
        ENNReal.ofReal (K₀ * X.record.q.η)) (θ : Sphere) : AngleBounds Z K₀ θ := by
  have hn (i : Fin 9) {m : Event → ℝ}
      (hm : ∀ q : Event, q.1 ∈ Icc 0 X.S → m q = coefficientLength X.phase θ i q) (v : ℝ)
      (q : ℝ≥0∞) (hq : q ∈ ({2,4,6} : Set ℝ≥0∞)) :
      eLpNorm m q (Z.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * X.record.q.η) := by
    rw [hZ.norm_eq hm q v θ]
    have h₂ : 2 ≤ q ∧ q ≤ 6 := by
      rcases hq with rfl | rfl | rfl <;> constructor <;> norm_num
    exact ownNorm_le_iff.mp (hM i q h₂.1 h₂.2) θ (mem_univ θ) v
  exact {
    trace := fun q hq => by
      rw [(hZ.symbols hq θ).2.1]
      exact ht q hq θ
    chi := hn 3 fun q hq => hZ.length_eq hq θ .chi
    d := hn 4 fun q hq => hZ.length_eq hq θ .d
    k := hn 8 fun q hq => hZ.length_eq hq θ .k
    zeta := hn 7 fun q hq => hZ.length_eq hq θ .zeta
    turn := hn 1 fun q hq => hZ.turn_eq hq θ }

section Energies
variable {a : ℝ} {θ : Sphere} {v : ℝ}
    (he : sevenEnergies X.T minus θ (-v) X.S ≤ ENNReal.ofReal a)
include he

/-- `‖χ(0)‖_{L⁴(dA₀)}` is a term of the energy of `χ`. -/
theorem cap_four : eLpNorm (fun x => ordinaryLength Z.phase θ .chi (0,x)) 4 (Z.area 0 v θ) ≤
    ENNReal.ofReal a := by
  have h₀ : (0:ℝ) ∈ Icc 0 X.S := ⟨le_rfl,X.T.pos.le⟩
  have e : (fun x => ordinaryLength Z.phase θ .chi ((0:ℝ),x)) = fun x : Space =>
      X.phase.size (0,x) θ (chiField X.T minus θ (0,x)) :=
    funext fun x => hZ.length_eq (q := (0,x)) h₀ θ .chi
  rw [e,hZ.area_eq h₀ v θ,(signed_levels X.T θ v).2 0]
  exact le_trans le_add_self (six_energies he).1

/-- `‖d_Pν₀‖_{L²(dt dA_t)}` is at most twice a term of the energy of `ν₀`. -/
theorem mean_two : Z.faceNorm v θ (fun q => Z.phase.size q θ
    (one (Z.phase.gradP θ (fun q => (Z.phase.jet q θ).nu) q))) ≤ ENNReal.ofReal (2 * a) := by
  have hS := hZ.same
  have hν : SameValues (Time.Domain.closedInterval X.T.pos)
      (fun q => (Z.phase.jet q θ).nu) fun q => (X.phase.jet q θ).nu := fun q hq => by
    dsimp only
    rw [hS.jet hq]
  have h₁ := hZ.norm_le (m := fun q => Z.phase.size q θ
      (one (Z.phase.gradP θ (fun q => (Z.phase.jet q θ).nu) q)))
    (m' := fun q => X.phase.size q θ (X.phase.nabla θ (nuField X.T minus θ) q))
    (fun q hq => ?_) one_le_two ENNReal.ofNat_ne_top v θ
  · refine h₁.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    refine mul_le_mul_right (le_trans ?_ (six_energies he).2.2.2.2.1) 2
    exact ((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add
  · have h₂ : X.phase.nabla θ (nuField X.T minus θ) q =
        one (X.phase.gradP θ (fun q => (X.phase.jet q θ).nu) q) :=
      FIO.Face.nabla_rank_zero (h.buffer minus) θ
        (f := fun q θ => (X.phase.jet q θ).nu) Dispersive.Rays.joint_nu hq
    rw [h₂]
    exact (hS.size hq θ _).trans (congrArg (fun a => X.phase.size q θ (one a)) (hS.gradP hq θ hν))

end Energies

end Curvature.Aggregation.PrefixData.Base.IsSigned
