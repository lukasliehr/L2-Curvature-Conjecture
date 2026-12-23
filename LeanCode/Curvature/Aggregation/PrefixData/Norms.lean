import Curvature.Aggregation.PrefixData.Notation

/-!
# Own, section and mixed norms of angle-indexed fields

The norms of `st:fd147-3:notation`. The own norm is the supremum of the norms in `L^q(dt dA_t)` on
the faces `{u_- = v}` over the given angles and all real levels, and the section norm is the
supremum of the norms in `L^q(dA_t)` also over `t ∈ [0,S]`. On a face, `Q = L_y^∞L_t²` and
`𝖲 = L_y²L_t^∞` use Lebesgue measures in the transported graph chart. All norms are extended.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional
open TransportCap (mixed)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} (T : TransportedDatum S) {E : Type*} [ENorm E]

/-- The own norm. It is the supremum over the angles in `Ω` and all levels v of the norms in
`L^q(dt dA_t)` on the faces `{u_- = v}`. -/
def ownNorm (Ω : Set Sphere) (q : ℝ≥0∞) (F : Event → Sphere → E) : ℝ≥0∞ :=
  ⨆ θ ∈ Ω, ⨆ v : ℝ, eLpNorm (fun p => F p θ) q (PhaseSlab.face (T.phase minus) v θ)

/-- The section norm. It is the supremum over the angles in `Ω`, the times in `[0,S]` and all
levels v of the norms in `L^q(dA_t)` on the sections `{u_-(t,·) = v}`. -/
def sectionNorm (Ω : Set Sphere) (q : ℝ≥0∞) (F : Event → Sphere → E) : ℝ≥0∞ :=
  ⨆ θ ∈ Ω, ⨆ t ∈ Icc 0 S, ⨆ v : ℝ,
    eLpNorm (fun x => F (t,x) θ) q (PhaseSlab.sectionArea (T.phase minus) t v θ)

variable {T} {Ω : Set Sphere} {q : ℝ≥0∞} {F : Event → Sphere → E} {a : ℝ≥0∞}

theorem ownNorm_le_iff : ownNorm T Ω q F ≤ a ↔ ∀ θ ∈ Ω, ∀ v : ℝ,
    eLpNorm (fun p => F p θ) q (PhaseSlab.face (T.phase minus) v θ) ≤ a := by
  simp only [ownNorm,iSup_le_iff]

theorem sectionNorm_le_iff : sectionNorm T Ω q F ≤ a ↔ ∀ θ ∈ Ω, ∀ t ∈ Icc 0 S, ∀ v : ℝ,
    eLpNorm (fun x => F (t,x) θ) q (PhaseSlab.sectionArea (T.phase minus) t v θ) ≤ a := by
  simp only [sectionNorm,iSup_le_iff]

variable (T) in
/-- The face `{u_- = v}` is the face of `v_-` at level `-v`, with the measure `dt dA_t`, and its
sections have the areas of the sections of `v_-`. -/
theorem signed_levels (θ : Sphere) (v : ℝ) :
    PhaseSlab.face (T.phase minus) v θ = ownFace T minus θ (-v) S ∧
      ∀ t, PhaseSlab.sectionArea (T.phase minus) t v θ = faceArea T minus θ (-v) t := by
  refine ⟨?_,fun t => ?_⟩
  · rw [ownFace,neg_neg]
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    filter_upwards [PhaseSlab.face_ae (T.phase minus) (mem_univ θ) v] with q hq
      using ⟨hq.1,mem_univ _⟩
  · rw [faceArea,neg_neg]

/-- The own norm in the signed levels of `v_-`. -/
theorem ownNorm_signed : ownNorm T Ω q F = ⨆ θ ∈ Ω, ⨆ c : ℝ,
    eLpNorm (fun p => F p θ) q (ownFace T minus θ c S) := by
  refine iSup_congr fun θ => iSup_congr fun _ => ?_
  rw [← (Equiv.neg ℝ).iSup_comp (g := fun c => eLpNorm (fun p => F p θ) q (ownFace T minus θ c S))]
  exact iSup_congr fun v => by rw [(signed_levels T θ v).1]; rfl

/-- The section norm in the signed levels of `v_-`. -/
theorem sectionNorm_signed : sectionNorm T Ω q F = ⨆ θ ∈ Ω, ⨆ t ∈ Icc 0 S, ⨆ c : ℝ,
    eLpNorm (fun x => F (t,x) θ) q (faceArea T minus θ c t) := by
  refine iSup_congr fun θ => iSup_congr fun _ => iSup_congr fun t => iSup_congr fun _ => ?_
  rw [← (Equiv.neg ℝ).iSup_comp
    (g := fun c => eLpNorm (fun x => F (t,x) θ) q (faceArea T minus θ c t))]
  exact iSup_congr fun v => by rw [(signed_levels T θ v).2]; rfl

/-! ### Mixed norms in the graph chart -/

section Mixed
variable {h : UniformDatum T Λ} (L : LabelCharts h) (θ : Sphere) (v : ℝ)

/-- The norm `Q = L_y^∞L_t²` on the face `{u_- = v}`, with Lebesgue `dt`, `dy` in the transported
graph chart of `v_-` at level `-v`. -/
def graphQ (F : Event → E) : ℝ≥0∞ :=
  mixed (volume : Measure R₂) (Icc 0 S) ⊤ 2 fun z => F ((L.graphChart minus θ).face (-v) z)

/-- The norm `𝖲 = L_y²L_t^∞` on the face `{u_- = v}` in the same chart. -/
def graphS (F : Event → E) : ℝ≥0∞ :=
  mixed (volume : Measure R₂) (Icc 0 S) 2 ⊤ fun z => F ((L.graphChart minus θ).face (-v) z)

/-- The norm `Q` of a length is at most its supremum over the rays of the face. -/
theorem graphQ_le {k : ℕ} (H : SlotField k) :
    graphQ L θ v (fieldLength T minus θ H) ≤ rayNorm T minus θ (-v) S H := by
  rw [(L.graphChart minus θ).rayNorm_eq h (-v) le_rfl H,graphQ,mixed,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  rw [enorm_eq_self]
  exact le_iSup (fun y : R₂ => eLpNorm (fun t => (T.phase minus).size
    (t,(L.graphChart minus θ).X (t,(-v,y))) θ (H (t,(L.graphChart minus θ).X (t,(-v,y))))) 2
      (volume.restrict (Icc 0 S))) y

/-- The norm `𝖲` of a continuous magnitude is the norm in `L²(dy)` of its time maximum. -/
theorem graphS_eq {m : Event → ℝ} (hm : ContinuousOn m (faceSet T minus θ (-v) S)) :
    graphS L θ v m = (L.graphChart minus θ).maxNorm (-v) S m := by
  rw [(L.graphChart minus θ).maxNorm_eq T.pos.le le_rfl hm]
  exact congrArg (fun g => eLpNorm g 2 volume) (funext fun y =>
    (FixedFace.Traces.Labels.rayTime_eq (.inl T.pos.ne') _).symm)

end Mixed

end Curvature.Aggregation.PrefixData
