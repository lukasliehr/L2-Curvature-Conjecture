import Curvature.Regional.Algebra

/-!
# Regional energy and optical flux

Definition 120.11 (`st:global-maximal:regional-norms`). The time
supremum is over the actual closed interval. Each flux uses the
first slot and the original face measure. All restrictions are made
before taking the norm, so values chosen off D are irrelevant.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Angular (Sphere)
open Registration (UnitSlab UnitPhase UnitSources)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} (R : UnitSlab terminal) {m n : ℕ}

def energy (W : Field R (m+1)) (D : Set R.M) : ℝ≥0∞ :=
  ⨆ s : R.J, eLpNorm (length R W ∘ R.j s) 2 ((R.μ s).restrict (R.j s ⁻¹' D))

def bulk (W : Field R (m+1)) (D : Set R.M) : ℝ≥0∞ :=
  eLpNorm (length R W) 2 (R.dV.restrict D)

variable {R}

def faceLength (P : UnitPhase R) (W : Field R (m+1)) (θ : Sphere) (p : R.M) :=
  length R (inserted R W (P.L θ)) p

def faceNorm (P : UnitPhase R) (W : Field R (m+1)) (D : Set R.M) (θ : Sphere) (v : ℝ) :=
  eLpNorm (fun q : P.face θ v => faceLength P W θ q.val) 2
    ((P.μL θ v).restrict (Subtype.val ⁻¹' D))

def flux (ph : Fin n → UnitPhase R) (W : Field R (m+1)) (D : Set R.M) : ℝ≥0∞ :=
  ⨆ i, ⨆ θ, ⨆ v, faceNorm (ph i) W D θ v

variable {ph : Fin n → UnitPhase R}

def masked (G : UnitSources ph) (W : Field R (m+1)) (D : Set R.M)
    (γ : G.Γ) (θ : Sphere) (v : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun q : (G.phase γ).face θ v => faceLength (G.phase γ) W θ q.val) 2
    ((G.faceMeasure γ θ v).restrict (Subtype.val ⁻¹' D))

theorem face_le (ph : Fin n → UnitPhase R) (W : Field R (m+1)) (D : Set R.M)
    (i : Fin n) (θ : Sphere) (v : ℝ) :
    faceNorm (ph i) W D θ v ≤ flux ph W D :=
  le_iSup_of_le i (le_iSup_of_le θ (le_iSup_of_le v le_rfl))

theorem masked_le (G : UnitSources ph) (W : Field R (m+1)) (D : Set R.M)
    (γ : G.Γ) (θ : Sphere) (v : ℝ) :
    masked G W D γ θ v ≤ faceNorm (G.phase γ) W D θ v :=
  eLpNorm_mono_measure _ (Measure.restrict_mono_measure Measure.restrict_le_self _)

theorem masked_le_flux (G : UnitSources ph) (W : Field R (m+1)) (D : Set R.M)
    (γ : G.Γ) (θ : Sphere) (v : ℝ) : masked G W D γ θ v ≤ flux ph W D :=
  (masked_le G W D γ θ v).trans (face_le ph W D (G.branch γ) θ v)

theorem face_null (P : UnitPhase R) (W : Field R (m+1)) (D : Set R.M) (θ : Sphere) (v : ℝ)
    (hn : P.μL θ v (Subtype.val ⁻¹' D) = 0) : faceNorm P W D θ v = 0 := by
  rw [faceNorm,Measure.restrict_eq_zero.mpr hn,eLpNorm_measure_zero]

theorem energy_null (W : Field R (m+1)) (D : Set R.M)
    (hn : ∀ s : R.J, R.μ s (R.j s ⁻¹' D) = 0) : energy R W D = 0 := by
  rw [energy]
  exact le_antisymm (iSup_le (fun s => by rw [Measure.restrict_eq_zero.mpr (hn s),eLpNorm_measure_zero])) bot_le

theorem length_eq (W : Field R m) (p : R.M) :
    length R W p = √(∑ j : Fin m → Slot,
      Tensor.components (R.C.frame p) 0 m (W p) (Fin.elim0,j) ^ 2) := by
  change √(R.C.metric.observerSquared (normal_unit (R.C.timelike p)) (W p)) = _
  rw [R.C.metric.observerSquared_ortho _ (R.C.orthonormal p) (R.C.first p),
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]

theorem faceLength_one (P : UnitPhase R) (W : Field R 1) (θ : Sphere) (p : R.M) :
    faceLength P W θ p = |Tensor.oneFormEquiv _ (W p) (P.L θ p)| := by
  letI := tangent_finite A p
  rw [faceLength,length_eq,Fintype.sum_subsingleton _ Fin.elim0,Tensor.scalar_component,
    inserted,Tensor.insert_oneForm,Real.sqrt_sq_eq_abs]

end Curvature.Regional
