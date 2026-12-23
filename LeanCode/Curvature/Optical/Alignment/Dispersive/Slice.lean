import Curvature.Optical.Alignment.Dispersive.Lapse
import Curvature.Optical.Alignment.Dispersive.Pointwise
import Curvature.Strategy.Provisional.JointPhase

/-!
# The dispersive conditions on a single slice

The case `S = 0` of Lemma `st:fd115-3:dispersive`. The conditions (D1)-(D5) of
`st:dispersive:setting` and the alignment of `st:curved:alignment` are read on the slice. The normal
and the null lapse are those of the phase at time zero, and the optical map is `(v_σ,d_ωv_σ)` with
the differential raised by the round metric. They follow from the pointwise bounds of the null
lapse, one isometry at every point and the optical chart of the datum.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Real RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Coarea (vectorLength)
open Dispersive (Target angularD angularGradient)
open Optical.NormalData (Family Sign Ψ)
open Optical.NormalizedPhase (AngularBasis join join_succ label labelIso labelIso_succ label_fst)
open PhaseSlab.SliceTangent (form)
open Strategy.Provisional

variable {K Λ η : ℝ}

/-- The label map in an orthonormal basis of the round tangent plane, with the covector raised by
the round metric. -/
theorem phase_labels {θ : Sphere} (a : AngularBasis θ) (U : Family) (t : ℝ) (x : Space) :
    planeLabels a ((label a).symm (Ψ U t θ x)) =
      WithLp.toLp 2 (U (t,x,θ),angularGradient (fun ν => U (t,x,ν)) θ) := by
  have h : join ((label a).symm (Ψ U t θ x)) = labelIso a (Ψ U t θ x) := join.apply_symm_apply _
  rw [planeLabels_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · rw [← label_fst a,(label a).apply_symm_apply]
    rfl
  · refine a.repr.injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    rw [a.repr_apply_apply,real_inner_comm,Dispersive.angularGradient_pair,← join_succ,h,
      labelIso_succ]
    rfl

namespace CapBackground
variable (B : CapBackground Λ) (σ : Sign)

/-- The optical map `(v_σ,d_ωv_σ)` of the slice. -/
def opticalMap (θ : Sphere) (x : Space) : Target θ :=
  WithLp.toLp 2 (B.v σ (x,θ),angularGradient (fun ν => B.v σ (x,ν)) θ)

/-- The conditions (D1)-(D5) with the number `ε` on a single slice. -/
structure DispersiveSlice (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/20
  lapse : ∀ x, B.n x ∈ Icc (1/2:ℝ) 2
  phase : ∀ (x : Space) (θ : Sphere),
    |B.b σ θ x - 1| + ‖angularD (fun ν => B.b σ ν x) θ‖ ≤ ε
  gram : ∀ (x : Space) (θ : Sphere) (v w : planeAt θ),
    |form B.g x (B.W σ θ v x) (B.W σ θ w x) - ⟪v,w⟫| ≤ ε * ‖v‖ * ‖w‖
  normals : ∀ (x : Space) (θ ν : Sphere),
    (1 - ε) * ‖θ.val - ν.val‖ ≤ vectorLength B.g (p := x) (B.V σ θ x - B.V σ ν x) ∧
      vectorLength B.g (p := x) (B.V σ θ x - B.V σ ν x) ≤ (1 + ε) * ‖θ.val - ν.val‖
  charts : ∀ θ : Sphere, ∃ e : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Target θ)⟯ Target θ,
    ⇑e = B.opticalMap σ θ

/-- The `δ`-alignment on a single slice. -/
structure AlignedSlice (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/10
  isometry : ∀ x : Space, ∃ Q : Space →L[ℝ] Space, (∀ u w, form B.g x (Q u) (Q w) = ⟪u,w⟫) ∧
    ∀ θ : Sphere, alignmentError B.g x (fun ν => B.V σ ν x) Q θ ≤ δ

end CapBackground

namespace CapData
variable (D : CapData K Λ η) (σ : Sign)

/-- The optical maps of the slice are global charts. -/
theorem optical_charts (θ : Sphere) : ∃ e : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Target θ)⟯ Target θ,
    ⇑e = D.opticalMap σ θ := by
  refine ⟨(D.optical σ θ).symm.trans (planeLabels (D.round σ θ)).toDiffeomorph,
    funext fun x => ?_⟩
  change planeLabels (D.round σ θ) ((D.optical σ θ).symm x) = _
  rw [D.optical_symm σ θ x,phase_labels]
  rfl

/-- The conditions on the slice from the pointwise bounds and the isometries. -/
theorem slice_conditions {ε δ : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1/20) (hc : 3*δ ≤ ε)
    (hb : ∀ (x : Space) (θ : Sphere), |D.b σ θ x - 1| + ‖angularD (fun ν => D.b σ ν x) θ‖ ≤ ε)
    (hQ : ∀ x : Space, ∃ Q : Space →L[ℝ] Space, (∀ u w, form D.g x (Q u) (Q w) = ⟪u,w⟫) ∧
      ∀ θ, alignmentError D.g x (fun ν => D.V σ ν x) Q θ ≤ δ) :
    D.DispersiveSlice σ ε ∧ D.AlignedSlice σ δ := by
  have hπ : π/2*δ ≤ ε := by nlinarith [Real.pi_lt_four]
  have hq : 2*δ+δ^2 ≤ ε := by nlinarith
  refine ⟨⟨by linarith,hε,fun x => ⟨(D.lapse x).1,(D.lapse x).2.trans one_le_two⟩,hb,
    fun x θ v w => ?_,fun x θ ν => ?_,D.optical_charts σ⟩,⟨hδ,by linarith,hQ⟩⟩
  · obtain ⟨Q,h₁,h₂⟩ := hQ x
    exact (gram_error h₁ h₂ hδ.le θ v w).trans (by gcongr)
  · obtain ⟨Q,h₁,h₂⟩ := hQ x
    have hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 (fun ν => D.V σ ν x) := fun ν =>
      ((D.phase σ).N_angle x ν).of_le (by simp)
    have h := chord_error h₁ h₂ hN hδ.le θ ν
    exact ⟨le_trans (by gcongr) h.1,h.2.trans (by gcongr)⟩

end CapData
end Curvature.Optical.Alignment
