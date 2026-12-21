import Curvature.Registration.Prefix.Jets.Norms
import Curvature.Registration.Prefix.Budgets.Conditions
import Curvature.Regional.Atoms

/-!
# Contracting all four directions against a represented entry

For `jet:source`, first evaluate the multiplier on the full
null covector. The bound on a represented cut follows from the
unweighted full flux since the lapse is at most one. No restriction
of a bulk equivalence class to a level set is used.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Family (Base unweightedMeasure)
local notation "A" => 𝓡∂ 4
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem weighted_le {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (v : ℝ) :
    P.μL θ v ≤ unweightedMeasure P θ v := by
  rw [Family.weighted_measure]
  refine le_trans (withDensity_mono ?_) (withDensity_one (μ := unweightedMeasure P θ v)).le
  exact .of_forall fun p => (ENNReal.ofReal_le_ofReal (R.cartan.lapse_le p.val)).trans_eq
    ENNReal.ofReal_one

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {D : SignedReference s cStar Cext M η}
    (I : Base W F D) {φ : I.cap.R.M → ℝ}
    (Q : UnitRepresentation I.cap.B.phases 2 φ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def evaluate (B : Slot → I.cap.R.M → V) (x : I.cap.R.M) (L : TangentSpace A x) :=
  ∑ i, I.cap.R.g x L (I.cap.R.C.e i x) • B i x

def directional (φ : I.cap.R.M → ℝ) (B : Slot → I.cap.R.M → V) (x : I.cap.R.M) :=
  ∑ i, Connection.D A (I.cap.R.C.e i) φ x • B i x

variable (q : ℕ) {C : ℝ}
    (B : Slot → I.cap.R.M → V)
    (hB : ∀ i θ, ∀ x ∈ I.D, ‖evaluate I B x ((I.cap.B.phases i).L θ x)‖ ≤
      C * Regional.length I.cap.R (I.cap.R.insertL q (I.cap.B.phases i) θ) x)

include hB in
theorem face_bound (γ : Q.sources.Γ) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun x : Q.family.faceSet γ θ v =>
      evaluate I B x.val (Q.family.L γ θ x.val)) 2
      ((Q.family.faceMeasure γ θ v).restrict (Subtype.val ⁻¹' I.D)) ≤
        ENNReal.ofReal C * I.Gq q := by
  let i := Q.sources.branch γ
  let P := I.cap.B.phases i
  let ℓ := Regional.length I.cap.R (I.cap.R.insertL q P θ)
  have he : ∀ᵐ x ∂Q.family.faceMeasure γ θ v,
      I.cap.R.τ x.val ∈ interior (Q.family.cut γ) :=
    ae_iff.mpr (Q.family.face_ends γ θ v)
  have hm : MeasurableSet {x | P.u θ x = v} := measurableSet_eq_fun
    (Coarea.scalar_contMDiff (P.setting θ).smooth_u).continuous.measurable measurable_const
  have ht := MeasurableEmbedding.subtype_coe (Q.family.face_measurable γ θ v)
  have hu : MeasurableEmbedding (Subtype.val : P.face θ v → I.cap.R.M) :=
    MeasurableEmbedding.subtype_coe hm
  let μ := Q.family.faceMeasure γ θ v
  have hD : MeasurableSet (Subtype.val ⁻¹' I.D : Set (Q.family.faceSet γ θ v)) :=
    I.compactD.measurableSet.preimage measurable_subtype_coe
  have hp : ∀ᵐ x ∂μ.restrict (Subtype.val ⁻¹' I.D),
      ‖evaluate I B x.val (Q.family.L γ θ x.val)‖ ≤ C * ‖ℓ x.val‖ := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hD] with x hx hd
    rw [Q.retains.L γ θ x.val (by rwa [← Q.retains.cut_eq]),Real.norm_of_nonneg
      (show 0 ≤ ℓ x.val from Real.sqrt_nonneg _)]
    exact hB i θ _ hd
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp 2).trans (mul_le_mul_right ?_ _)
  have hs : I.slotFlux q P θ v ≤ I.Gq q :=
    le_iSup_of_le i (le_iSup_of_le θ (le_iSup_of_le v le_rfl))
  refine le_trans ?_ hs
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD,Base.slotFlux,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (I.compactD.measurableSet.preimage measurable_subtype_coe)]
  change eLpNorm ((I.D.indicator ℓ) ∘ Subtype.val) 2 (Q.family.faceMeasure γ θ v) ≤
    eLpNorm ((I.D.indicator ℓ) ∘ Subtype.val) 2 (unweightedMeasure P θ v)
  rw [← ht.eLpNorm_map_measure,Q.retains.face_measure]
  erw [hu.eLpNorm_map_measure]
  exact eLpNorm_mono_measure _ (Measure.restrict_le_self.trans (weighted_le P θ v))

variable [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

include hB in
theorem atom_bound (hc : ∀ i, ContinuousOn (B i) I.D) :
    eLpNorm (directional I φ B) 2 (I.cap.R.dV.restrict I.D) ≤
      ENNReal.ofReal (4*π) * Q.coefficient.budget * (ENNReal.ofReal C * I.Gq q) := by
  have H := Regional.atoms_continuous b₄ Q.represents I.compactD B hc
    (face_bound I Q q B hB)
  rw [← ENNReal.ofReal_mul (by positivity),show 2*√2*π*√2 = 4*π by
    rw [mul_right_comm _ π, mul_assoc 2 _ (√2),Real.mul_self_sqrt (by norm_num)]
    ring] at H
  exact H

end Curvature.Registration.Prefix.Source
