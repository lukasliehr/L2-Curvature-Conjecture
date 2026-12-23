import Curvature.Optical.Alignment.ConnectionsCap
import Curvature.Optical.Alignment.ComponentCap
import Curvature.Optical.Alignment.Residual.Initial
import Curvature.Strategy.Framed.Estimates.LeafFrame

/-!
# The initial rotation of the alignment data

The first step of Lemma `st:fd115-3:residual` for the two records. The bounds of the data on the
first slice are the hypotheses of the rotation lemma. The spatial connection array of the product at
time zero is the array of the Levi-Civita connection of the slice, because the slice connection is
the projection of the connection of the product. One matrix R serves both signs, with `O_σ = σRᵀ`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Matrix Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Optical.NormalData (Event Sign)
open PhaseSlab (SliceTangent.form)
open Strategy.Provisional

variable {K Λ S η : ℝ}

namespace CapBackground
variable (B : CapBackground Λ) (σ : Sign) (θ : Sphere) (O : Matrix (Fin 3) (Fin 3) ℝ)
  (v : planeAt θ)

/-- The residual `F_i = g(W,E_i) - (Ov)_i` on a single slice. -/
def residual (i : Fin 3) (x : Space) : ℝ := B.comp σ θ v i x - (O *ᵥ v.val.ofLp) i

end CapBackground

namespace Background
variable (B : Background Λ S) (σ : Sign) (θ : Sphere) (O : Matrix (Fin 3) (Fin 3) ℝ)
  (v : planeAt θ)

/-- The residual `F_i = g(W,E_i) - (Ov)_i` on the slab. -/
def residual (i : Fin 3) (q : Event) : ℝ := B.comp σ θ v i q - (O *ᵥ v.val.ofLp) i

/-- The spatial array of the product is the connection array of the slice in its frame. -/
theorem slice_array {t : ℝ} (ht : t ∈ Icc 0 S) (I : Fin 3 × Fin 3 × Fin 3) (x : Space) :
    sliceArray (B.toFramed.leaf_riemannian ht) (fun i x => (B.frame (t,x) i.succ).2) I x =
      spatialArray B.toFields I (t,x) := by
  obtain ⟨j,l,i⟩ := I
  refine Eq.trans ?_ ((B.toFramed.leafBasis_rotation ht j l i x).trans ?_)
  · simp only [LeafInverse.Frame.rotation,B.toFramed.leafBasis_apply]
    rfl
  · change _ = Connection.sign l.succ * _
    rw [show Connection.sign l.succ = 1 from if_neg (Fin.succ_ne_zero l),one_mul]

/-- The derivatives of the array along the frame are its slice derivatives. -/
theorem slice_array_deriv {t : ℝ} (ht : t ∈ Icc 0 S) (J : Fin 3 × (Fin 3 × Fin 3 × Fin 3))
    (x : Space) : B.toFields.d (spatialArray B.toFields) J (t,x) =
      fderiv ℝ (sliceArray (B.toFramed.leaf_riemannian ht)
        (fun i x => (B.frame (t,x) i.succ).2) J.2) x (B.frame (t,x) J.1.succ).2 := by
  have h : (fun x => spatialArray B.toFields J.2 (t,x)) =
      sliceArray (B.toFramed.leaf_riemannian ht) (fun i x => (B.frame (t,x) i.succ).2) J.2 :=
    funext fun x => (B.slice_array ht J.2 x).symm
  rw [← h]
  refine Eq.trans ?_ (slice_fderiv (S := S) (B.conn_smooth J.2.1.succ J.2.2.1.succ J.2.2.2.succ)
    (p := (t,x)) ht _).symm
  exact congrArg (fderivWithin ℝ (spatialArray B.toFields J.2) (Lapse.slab S) (t,x))
    (B.frame_succ (mem_slab ht) J.1)

/-- The bounds of the array on a slice are bounds for the connection array of the slice. -/
theorem slice_array_norm {t : ℝ} (ht : t ∈ Icc 0 S) :
    sliceNorm B.toFields t 2 (spatialArray B.toFields) +
      sliceNorm B.toFields t 2 (B.toFields.d (spatialArray B.toFields)) =
    eLpNorm (fun x => √(∑ I, sliceArray (B.toFramed.leaf_riemannian ht)
        (fun i x => (B.frame (t,x) i.succ).2) I x ^ 2)) 2
        ((B.toFramed.leaf_riemannian ht).volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) +
      eLpNorm (fun x => √(∑ J : Fin 3 × (Fin 3 × Fin 3 × Fin 3),
        fderiv ℝ (sliceArray (B.toFramed.leaf_riemannian ht)
          (fun i x => (B.frame (t,x) i.succ).2) J.2) x (B.frame (t,x) J.1.succ).2 ^ 2)) 2
        ((B.toFramed.leaf_riemannian ht).volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) := by
  simp only [B.slice_array ht,← B.slice_array_deriv ht]
  rw [sliceNorm,sliceNorm,B.toFramed.leaf_volume ht]
  rfl

end Background

namespace CapData
variable (D : CapData K Λ η)

/-- The initial rotation on a single slice. -/
theorem initial_rotation : ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ σ : Sign,
    σ.val • Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ ∀ (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 →
      ∀ i x, |D.residual σ θ (σ.val • Rᵀ) v i x| ≤ initialCost K Λ * √η := by
  have hA := D.spatial
  rw [D.norm_eq,D.norm_eq] at hA
  obtain ⟨R,hR,H⟩ := slice_rotation D.riemannian D.one D.one_ratio D.range D.compared D.smooth_E
    D.ortho D.cap_metric hA
  refine ⟨R,hR,fun σ => ?_⟩
  obtain ⟨h₁,h₂⟩ := H σ.val σ.prop.symm (fun x ν => D.V σ ν x) (fun x ν => (D.phase σ).N_angle x ν)
    (fun x ν => (le_add_of_nonneg_left (abs_nonneg _)).trans (D.cap_normal σ ν x))
    fun x ν => D.cap_hessian σ ν x
  exact ⟨h₁,fun θ v hv i x => h₂ x θ v hv i⟩

end CapData

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η)

/-- The initial rotation on the first slice of a slab. -/
theorem initial_rotation : ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ σ : Sign,
    σ.val • Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ ∀ (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 →
      ∀ i (x : Space), |D.residual σ θ (σ.val • Rᵀ) v i (0,x)| ≤ initialCost K Λ * √η := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.length.le
  have hz (x : Space) : ((0:ℝ),x) ∈ Lapse.slab S := ⟨h₀,mem_univ _⟩
  have hA := D.spatial 0 h₀
  rw [D.slice_array_norm h₀] at hA
  obtain ⟨R,hR,H⟩ := slice_rotation (D.toFramed.leaf_riemannian h₀)
    (E := fun i x => (D.frame (0,x) i.succ).2) D.one D.one_ratio D.range
      (fun x v => D.compared (0,x) (hz x) v) (fun i => D.toFramed.frame_slice_smooth i h₀)
        (fun x i l => D.spatial_ortho (hz x) i l) D.cap_metric hA
  refine ⟨R,hR,fun σ => ?_⟩
  obtain ⟨h₁,h₂⟩ := H σ.val σ.prop.symm (fun x ν => D.datum.V σ (0,x) ν)
    (fun x ν => normal_angle D.datum σ h₀ ν)
    (fun x ν => (le_add_of_nonneg_left (abs_nonneg _)).trans (D.cap_normal σ ν x))
    fun x ν => D.cap_hessian σ ν x
  exact ⟨h₁,fun θ v hv i x => h₂ x θ v hv i⟩

end SlabData
end Curvature.Optical.Alignment
