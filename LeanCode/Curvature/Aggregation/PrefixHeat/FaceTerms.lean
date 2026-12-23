import Curvature.Aggregation.PrefixData.SliceBounds
import Curvature.Aggregation.PrefixHeat.CapHalf
import Curvature.Aggregation.PrefixHeat.OrdinaryRays
import Curvature.Aggregation.PrefixHeat.Transfer
import Curvature.FIO.Face.Pointwise

/-!
# The five face fields of a signed prefix

For Lemma `st:fd147-3:cut-heat`, step 2. On a datum of `D₀` with the optical estimates the first
norms, the ray norms, the lapse gradient, the traces `𝖰` and the norms of `Lν₀, ρ, ∇_B^P χ̂` on the
faces of a signed prefix are bounded by the ordinary, cap, lapse and ray bounds and by the flux. The
constants are the ones of the face records.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : DomainChoices p} {CA : ℝ} {k : RecordConstants} {Kg : ℝ} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C X}

/-! ### Bounds in the graph labels -/

section Graph
variable (E : OpticalEstimates C CA k Kg X D) (θ : Sphere) (v : ℝ)
include E

/-- The strong norms of `χ, Bτ, d_Pτ, Lb, Bb, d_Pb` in the graph labels and the norm of `∇_B^P χ̂`
in `n dt dA_t` are at most `C_o η`. -/
theorem OpticalEstimates.strong_rays :
    (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .chi) +
        (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .Btau) +
        (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .dPtau) +
        (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .Lb) +
        (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .Bb) +
        (D.labels.graphChart minus θ).maxNorm v X.S (ordinaryLength X.phase θ .dPb) ≤
          ENNReal.ofReal (k.ordinary * X.record.q.η) ∧
      eLpNorm (ordinaryLength X.phase θ .BchiHat) 2 (faceMeasure X.T minus θ v X.S) ≤
        ENNReal.ofReal (k.ordinary * X.record.q.η) := by
  obtain ⟨H,hK,-,ha,hm,ht,-,h⟩ := E.ordinary
  have hF := (h minus θ v).2.2.ordinary (s' := X.S) ⟨X.T.pos,le_rfl⟩
  have hL := PrefixHeat.link_rays
    (D.provisional.inputs.graph_link D.normal.comparison ha hm ht H hK minus θ v)
  exact ⟨hL.1.trans hF.1,hL.2.trans hF.1⟩

omit θ v in
/-- `|∇n| ≤ C_ℓ m` at every point of the closed slab. -/
theorem OpticalEstimates.lapse_gradient {q : Event} (hq : q.1 ∈ Icc 0 X.S) :
    gradientLength X.T.slab X.T.slab.n q ≤ k.lapse * X.record.q.m := by
  let B := X.record.datum.framed
  refine le_trans (le_of_eq ?_) (E.inputs.lapse.gradient E.inputs.small.1 (z := q) ⟨hq,mem_univ _⟩)
  exact (gradientLength_leaf B B.n hq q.2).trans (leaf_lengths B B.lapse_smooth hq q.2).1.symm

/-- The norm of `∇n` on the sections of the faces. -/
theorem OpticalEstimates.lapse_section {t : ℝ} (ht : t ∈ Icc 0 X.S) :
    eLpNorm (fun x => gradientLength X.T.slab X.T.slab.n (t,x)) 2 (faceArea X.T minus θ v t) ≤
      ENNReal.ofReal (k.lapse * X.record.q.m) := by
  let B := X.record.datum.framed
  refine le_trans (le_of_eq ?_) ((le_self_add.trans le_self_add).trans
    (E.inputs.lapse.at_time minus θ v ht))
  refine congrArg (eLpNorm · 2 _) (funext fun x => ?_)
  exact (gradientLength_leaf B B.n ht x).trans (leaf_lengths B B.lapse_smooth ht x).1.symm

end Graph

/-! ### The fields of a signed prefix -/

section Signed
variable (E : OpticalEstimates C CA k Kg X D) {K : ℝ} (hK : 2 ≤ K)
    (H : ∀ θ, (D.labels.toLabelCharts.graphChart minus θ).Comparison K)
    (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) (v : ℝ) (θ : Sphere)

local notation "𝒵" => X.signedPrefix D.labels.toLabelCharts hK H hη hb s σ

include E

/-- Item (2), the five coefficients. -/
theorem OpticalEstimates.first (F : CutField) : (𝒵).firstNorm F v θ ≤
    ENNReal.ofReal ((2 * k.ordinary + k.initial) * X.record.q.η) := by
  have hE : faceEnergy X.T minus θ (-v) X.S (F.tensor X.phase θ) ≤
      ENNReal.ofReal (k.ordinary * X.record.q.η) := by
    obtain ⟨h₁,h₂,h₃,h₄,-,h₆⟩ := six_energies (E.inputs.ordinary.energies minus θ (-v))
    cases F
    · exact h₁
    · exact h₂
    · exact h₆
    · exact h₃
    · exact h₄
  have hC : (𝒵).capHalf v θ (F.tensor (𝒵).phase θ) ≤
      ENNReal.ofReal (k.initial * X.record.q.η) :=
    (X.signed_capHalf D.labels.toLabelCharts hK H hη hb s σ E.inputs.cap F v θ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left E.inputs.input
        (zero_le_one.trans k.one_initial)))
  refine (X.signed_first D.labels.toLabelCharts hK H hη hb s σ v θ F).trans
    ((add_le_add (mul_le_mul_right hE 2) hC).trans_eq ?_)
  have h₀ := zero_le_one.trans k.one_ordinary
  have h₁ := zero_le_one.trans k.one_initial
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by have := hη.1; positivity) (by have := hη.1; positivity)]
  exact congrArg ENNReal.ofReal (by ring)

/-- Item (2), the ray norms, with the norm of `Bτ` in item (5). -/
theorem OpticalEstimates.signed_rays : (𝒵).rayS v θ .chi + (𝒵).rayS v θ .Btau +
    (𝒵).rayS v θ .dPtau + (𝒵).rayS v θ .Lb + (𝒵).rayS v θ .Bb + (𝒵).rayS v θ .dPb ≤
      ENNReal.ofReal (k.ordinary * X.record.q.η) := by
  have h (m : OrdinaryLength) := X.signed_rayS D.labels.toLabelCharts hK H hη hb s σ v θ m
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (h _))
    (h _)) (h _)).trans (E.strong_rays θ (-v)).1

/-- Item (2), the gradient of the lapse. -/
theorem OpticalEstimates.signed_lapse :
    (⨆ x ∈ Icc (0:ℝ) X.S ×ˢ (univ : Set Space), ‖(𝒵).lapseSlope x‖ₑ) +
      ⨆ t ∈ Icc 0 X.S, eLpNorm (fun x => (𝒵).lapseSlope (t,x)) 2 ((𝒵).area t v θ) ≤
        ENNReal.ofReal (2 * k.lapse * X.record.q.η) := by
  have h₀ := zero_le_one.trans k.one_lapse
  have hm : ENNReal.ofReal (k.lapse * X.record.q.m) ≤ ENNReal.ofReal (k.lapse * X.record.q.η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left E.inputs.small.2 h₀)
  have h₁ : (⨆ x ∈ Icc (0:ℝ) X.S ×ˢ (univ : Set Space), ‖(𝒵).lapseSlope x‖ₑ) ≤
      ENNReal.ofReal (k.lapse * X.record.q.m) := iSup₂_le fun q hq => by
    have hn : 0 ≤ (𝒵).lapseSlope q := Real.sqrt_nonneg _
    rw [Real.enorm_of_nonneg hn]
    exact ENNReal.ofReal_le_ofReal (E.lapse_gradient hq.1)
  have h₂ : (⨆ t ∈ Icc 0 X.S, eLpNorm (fun x => (𝒵).lapseSlope (t,x)) 2 ((𝒵).area t v θ)) ≤
      ENNReal.ofReal (k.lapse * X.record.q.m) := iSup₂_le fun t ht => by
    rw [X.signed_area D.labels.toLabelCharts hK H hη hb s σ v θ ht]
    exact E.lapse_section θ (-v) ht
  refine (add_le_add (h₁.trans hm) (h₂.trans hm)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by have := hη.1; positivity) (by have := hη.1; positivity)]
  exact congrArg ENNReal.ofReal (by ring)

/-- Item (3). -/
theorem OpticalEstimates.signed_traces : (𝒵).rayQ v θ .chi + (𝒵).rayQ v θ .d ≤
    ENNReal.ofReal (C.Cbr * X.record.q.η) := by
  have h₁ := X.signed_rayQ D.labels.toLabelCharts hK H hη hb s σ v θ .chi (chiField X.T minus θ)
    fun _ => rfl
  have h₂ := X.signed_rayQ D.labels.toLabelCharts hK H hη hb s σ v θ .d (defectField X.T minus θ)
    fun q => (size_scalar _).symm
  exact (add_le_add h₁ h₂).trans ((le_self_add.trans le_self_add).trans
    (E.inputs.rays minus θ (-v)))

/-- The norm of `Lν₀` on a face. -/
theorem OpticalEstimates.signed_rate : (𝒵).faceNorm v θ ((𝒵).nuRate θ) ≤
    ENNReal.ofReal (2 * k.ordinary * X.record.q.η) := by
  have hS := X.same_phase σ
  let g : Event → ℝ := fun q => diff (Time.Domain.closedInterval X.T.pos)
    (fun q => (X.phase.jet q θ).nu) q (X.phase.L q θ)
  have h₁ : ∀ q : Event, q.1 ∈ Icc 0 X.S → (𝒵).nuRate θ q = g q := fun q hq => by
    have e₁ : diff (Time.Domain.closedInterval X.T.pos) (fun q => ((𝒵).phase.jet q θ).nu) q =
        diff (Time.Domain.closedInterval X.T.pos) (fun q => (X.phase.jet q θ).nu) q :=
      Buffer.diff_same (E := Space) (fun q hq => congrArg (·.nu) (hS.jet hq θ)) hq
    exact (congrArg (fun L => L ((𝒵).L q θ)) e₁).trans (congrArg
      (diff (Time.Domain.closedInterval X.T.pos) (fun q => (X.phase.jet q θ).nu) q) (hS.L hq θ))
  have h₂ : eLpNorm g 2 (faceMeasure X.T minus θ (-v) X.S) =
      bulkNorm X.T minus θ (-v) X.S 2
        (Dispersive.Rays.nablaL (X.T.phase minus) θ (nuField X.T minus θ)) := by
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [faceMeasure_ae X.T minus θ (-v) (r := X.S)] with q hq
    have e₁ := FIO.Face.DP_rank_zero (X.uniform.buffer minus) θ
      (f := fun q θ => ((X.T.phase minus).jet q θ).nu) Dispersive.Rays.joint_nu hq.1
        ((X.T.phase minus).L q θ)
    have e₂ : (X.T.phase minus).size q θ
        (Dispersive.Rays.nablaL (X.T.phase minus) θ (nuField X.T minus θ) q) = |g q| :=
      (congrArg ((X.T.phase minus).size q θ) e₁).trans (size_scalar _)
    rw [e₂,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
  have h₃ := X.signed_norm D.labels.toLabelCharts hK H hη hb s σ v θ h₁ one_le_two
    ENNReal.ofNat_ne_top
  have h₄ := (six_energies (E.inputs.ordinary.energies minus θ (-v))).2.2.2.2.1
  have h₅ : bulkNorm X.T minus θ (-v) X.S 2
      (Dispersive.Rays.nablaL (X.T.phase minus) θ (nuField X.T minus θ)) ≤
        ENNReal.ofReal (k.ordinary * X.record.q.η) :=
    ((le_add_self.trans le_self_add).trans le_self_add).trans h₄
  rw [h₂] at h₃
  refine (h₃.trans (mul_le_mul_right h₅ 2)).trans_eq ?_
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two,mul_assoc]

/-- The norm of `ρ` on a face. -/
theorem OpticalEstimates.signed_flux : (𝒵).faceNorm v θ (fun q => (𝒵).phase.rho q θ) ≤
    ENNReal.ofReal (32 * X.record.q.η) := by
  have hS := X.same_phase σ
  have h₁ : ∀ q : Event, q.1 ∈ Icc 0 X.S → (𝒵).phase.rho q θ = X.phase.rho q θ := fun q hq => by
    have e₁ := hS.L hq θ
    have e₂ := hS.B hq θ
    change (1/4) * X.T.slab.four q ((increasing X.T σ).B q θ) ((increasing X.T σ).L q θ)
      ((increasing X.T σ).B q θ) ((increasing X.T σ).L q θ) = _
    rw [e₁,e₂]
    rfl
  have h₂ : eLpNorm (fun q => X.phase.rho q θ) 2 (faceMeasure X.T minus θ (-v) X.S) =
      bulkNorm X.T minus θ (-v) X.S 2 (rhoField X.T minus θ) := by
    refine eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
    have e₂ : (X.T.phase minus).size q θ (rhoField X.T minus θ q) = |X.phase.rho q θ| :=
      size_scalar _
    rw [e₂,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
  have h₃ := X.signed_norm D.labels.toLabelCharts hK H hη hb s σ v θ h₁ one_le_two
    ENNReal.ofNat_ne_top
  have h₄ : bulkNorm X.T minus θ (-v) X.S 2 (rhoField X.T minus θ) ≤
      ENNReal.ofReal (16 * X.record.q.m) :=
    ((le_add_self.trans le_self_add).trans le_self_add).trans (E.inputs.flux minus θ (-v))
  rw [h₂] at h₃
  refine (h₃.trans (mul_le_mul_right h₄ 2)).trans ?_
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith [E.inputs.small.2])

/-- Item (5). -/
theorem OpticalEstimates.signed_curvature : (𝒵).faceNorm v θ ((𝒵).nuRate θ) +
    (𝒵).faceNorm v θ (fun q => (𝒵).phase.rho q θ) +
    (𝒵).faceNorm v θ (ordinaryLength (𝒵).phase θ .BchiHat) + (𝒵).rayS v θ .Btau ≤
      ENNReal.ofReal ((5 * k.ordinary + 32) * X.record.q.η) := by
  have hS := X.same_phase σ
  have h₁ := E.signed_rate hK H hη hb s σ v θ
  have h₂ := E.signed_flux hK H hη hb s σ v θ
  have h₃ : (𝒵).faceNorm v θ (ordinaryLength (𝒵).phase θ .BchiHat) ≤
      ENNReal.ofReal (2 * k.ordinary * X.record.q.η) := by
    refine ((X.signed_norm D.labels.toLabelCharts hK H hη hb s σ v θ
      (fun q hq => hS.ordinaryLength hq θ .BchiHat) one_le_two ENNReal.ofNat_ne_top).trans
        (mul_le_mul_right (E.strong_rays θ (-v)).2 2)).trans_eq ?_
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two,mul_assoc]
  have h₄ : (𝒵).rayS v θ .Btau ≤ ENNReal.ofReal (k.ordinary * X.record.q.η) :=
    ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans (E.signed_rays hK H hη hb s σ v θ)
  have h₀ := zero_le_one.trans k.one_ordinary
  have h₅ := hη.1
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end Signed

end Curvature.Aggregation.PrefixData
