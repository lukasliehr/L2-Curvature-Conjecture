import Curvature.Aggregation.PrefixData.FaceMagnitudes
import Curvature.Aggregation.PrefixData.Norms
import Curvature.Aggregation.PrefixHeat.Signed
import Curvature.Optical.Buffer.Angular.OrdinaryLengths

/-!
# The norms of a signed prefix in the graph labels

For Lemma `st:fd147-3:cut-heat`, step 2. Both increasing branches have the values of `u_-` on the
closed slab, hence the same sections, areas, faces, lengths and screen derivatives. The face
`{u_- = v}` is the face of `v_-` at the level `-v`. Since `n ≥ 1/2` the bulk norms in `dt dA_t` are
at most twice those in `n dt dA_t`, and the mixed norms in the section charts are bounded by the
actual maxima and by the suprema over the rays in the graph labels.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData.Base

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength SameValues SamePhase)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- Both increasing branches have the values of `u_-` on the closed slab. -/
theorem same_phase (σ : Sign) : SamePhase (increasing X.T σ) X.phase where
  slab := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  phase t ht x θ := (X.increasing_eq σ (q := (t,x)) ht θ).trans
    (X.frame_fields (q := (t,x)) ht θ).1.1.symm

/-- The five coefficients of both branches agree on the closed slab. -/
theorem branch_tensor (σ : Sign) (F : CutField) (θ : Sphere) :
    SameValues (Time.Domain.closedInterval X.T.pos) (F.tensor (increasing X.T σ) θ)
      (F.tensor X.phase θ) := by
  intro q hq
  have h := (X.branch_fields σ hq θ).2.2.2.2
  cases F <;> simp only [CutField.tensor,h]

section Prefix
variable {Λ K : ℝ} {h : UniformDatum X.T Λ} (L : LabelCharts h) (hK : 2 ≤ K)
    (H : ∀ θ, (L.graphChart minus θ).Comparison K) (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) (v : ℝ) (θ : Sphere)

local notation "𝒵" => X.signedPrefix L hK H hη hb s σ

/-- The face `{u_- = v}` with `dt dA_t` is the own face of `v_-` at the level `-v`. -/
theorem signed_face : (𝒵).faceMeasure v θ = ownFace X.T minus θ (-v) X.S :=
  (agree_face (P := increasing X.T σ) (Q := X.phase) (θ := θ) (ν := θ)
    (fun q hq => (X.same_phase σ).phase q.1 hq q.2 θ) v).trans (signed_levels X.T θ v).1

/-- The area of the section `{u_- = v}` is the one of `v_-` at the level `-v`. -/
theorem signed_area {t : ℝ} (ht : t ∈ Icc 0 X.S) :
    (𝒵).area t v θ = faceArea X.T minus θ (-v) t :=
  (agree_area (P := increasing X.T σ) (Q := X.phase) (θ := θ) (ν := θ)
    (fun q hq => (X.same_phase σ).phase q.1 hq q.2 θ) ht v).trans ((signed_levels X.T θ v).2 t)

/-- Functions with the same values on the closed slab have norms on the face of a signed prefix at
most twice the ones in `n dt dA_t`. -/
theorem signed_norm {m m' : Event → ℝ} (hm : ∀ q : Event, q.1 ∈ Icc 0 X.S → m q = m' q)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) :
    eLpNorm m q ((𝒵).faceMeasure v θ) ≤ 2 * eLpNorm m' q (faceMeasure X.T minus θ (-v) X.S) := by
  rw [X.signed_face L hK H hη hb s σ v θ]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_own_le h minus θ (-v) m' hq hq')
  filter_upwards [ownFace_ae X.T minus θ (-v)] with q hq
  exact hm q hq.1

/-- The three bulk norms of item (2) are at most twice the energy of the coefficient. -/
theorem signed_first (F : CutField) : (𝒵).firstNorm F v θ ≤
    2 * faceEnergy X.T minus θ (-v) X.S (F.tensor X.phase θ) +
      (𝒵).capHalf v θ (F.tensor (𝒵).phase θ) := by
  have hS := X.same_phase σ
  have hF := X.branch_tensor σ F θ
  have h₁ := X.signed_norm L hK H hη hb s σ v θ
    (m := fun q => (𝒵).phase.size q θ (F.tensor (𝒵).phase θ q))
    (m' := fun q => X.phase.size q θ (F.tensor X.phase θ q))
    (fun q hq => (hS.size hq θ _).trans (congrArg _ (hF q hq))) one_le_two ENNReal.ofNat_ne_top
  have h₂ := X.signed_norm L hK H hη hb s σ v θ
    (m := fun q => (𝒵).phase.size q θ ((𝒵).phase.nabla θ (F.tensor (𝒵).phase θ) q))
    (m' := fun q => X.phase.size q θ (X.phase.nabla θ (F.tensor X.phase θ) q))
    (fun q hq => (hS.size hq θ _).trans (congrArg _ (hS.nabla hq θ hF)))
      one_le_two ENNReal.ofNat_ne_top
  have h₃ := X.signed_norm L hK H hη hb s σ v θ
    (m := fun q => (𝒵).phase.size q θ
      ((𝒵).phase.DP θ (F.tensor (𝒵).phase θ) q ((𝒵).L q θ)))
    (m' := fun q => X.phase.size q θ (X.phase.DP θ (F.tensor X.phase θ) q (X.phase.L q θ)))
    (fun q hq => (hS.size hq θ _).trans (congrArg _ ((hS.DP hq θ hF _).trans
      (congrArg _ (hS.L hq θ))))) one_le_two ENNReal.ofNat_ne_top
  rw [SignedPrefix.firstNorm]
  refine add_le_add ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_) le_rfl
  rw [← mul_add,← mul_add]
  exact mul_le_mul_right (le_self_add.trans le_self_add) 2

/-- The strong norm in the section chart is at most the norm of the actual maxima. -/
theorem signed_rayS (m : OrdinaryLength) : (𝒵).rayS v θ m ≤
    (L.graphChart minus θ).maxNorm (-v) X.S (ordinaryLength X.phase θ m) := by
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self,enorm_eq_self,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (ae_restrict_of_forall_mem measurableSet_Icc
    fun t ht => ?_)
  have h₁ := (X.same_phase σ).ordinaryLength (q := (t,L.graph minus θ t (-v,y))) ht θ m
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 X.S) => ENNReal.ofReal
    |ordinaryLength X.phase θ m ((L.graphChart minus θ).face (-v) (t,y))|) t ht)
  exact (congrArg enorm h₁).trans (Real.enorm_eq_ofReal_abs _)

/-- The ray norm in the section chart is at most the supremum over the rays of the face. -/
theorem signed_rayQ (m : OrdinaryLength) {k : ℕ} (F : SlotField k)
    (hF : ∀ q, ordinaryLength X.phase θ m q = fieldLength X.T minus θ F q) :
    (𝒵).rayQ v θ m ≤ rayNorm X.T minus θ (-v) X.S F := by
  refine le_trans (le_of_eq ?_) (graphQ_le L θ v F)
  refine congrArg (eLpNorm · ⊤ volume) (funext fun y => ?_)
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
  exact ((X.same_phase σ).ordinaryLength (q := (t,L.graph minus θ t (-v,y))) ht θ m).trans (hF _)

end Prefix

end Curvature.Aggregation.PrefixData.Base
