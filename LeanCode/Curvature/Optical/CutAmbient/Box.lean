import Curvature.Optical.CutAmbient.Vacuum

/-!
# Smooth ambient product boxes for the optical cuts

Local model for `st:ff098-1:ambient`. The time direction and all spatial
directions in the chart are available even if the distinguished point
lies on a face. No field equation or null condition is imposed outside
the original spacetime region.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutAmbient

open NormalFoliation Chart

/-- Smooth local data in time and a spatial chart. -/
structure Box (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dimension : finrank ℝ E = 3
  J : Set ℝ
  Y : Set E
  open_time : IsOpen J
  open_space : IsOpen Y
  n : ℝ × E → ℝ
  h : ℝ × E → Form E
  g : ℝ × E → Form (ℝ × E)
  U : ℝ × E → ℝ
  block : NormalFoliation.Block (J ×ˢ Y) n h g
  smooth : ContDiffOn ℝ ∞ U (J ×ˢ Y)
  negative : ∀ z ∈ J ×ˢ Y, (n z)⁻¹ * fderiv ℝ U z (time E) < 0

namespace Box

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Box E) {z : ℝ × E}

def W := D.J ×ˢ D.Y

theorem isOpen : IsOpen D.W := D.open_time.prod D.open_space

/-- The box back in the product of the time axis and the manifold. -/
def domain [TopologicalSpace M] (χ : OpenPartialHomeomorph M E) : Set (ℝ × M) :=
  D.J ×ˢ (χ.source ∩ χ ⁻¹' D.Y)

theorem open_domain [TopologicalSpace M] (χ : OpenPartialHomeomorph M E) :
    IsOpen (D.domain χ) :=
  D.open_time.prod (χ.isOpen_inter_preimage D.open_space)

theorem mem_domain [TopologicalSpace M] {χ : OpenPartialHomeomorph M E} {p : ℝ × M}
    (hx : p.2 ∈ χ.source) (hp : ClosedData.coords χ p ∈ D.W) : p ∈ D.domain χ :=
  ⟨hp.1,hx,hp.2⟩

def TU (z : ℝ × E) := (D.n z)⁻¹ * fderiv ℝ D.U z (time E)

def b (z : ℝ × E) := -(D.TU z)⁻¹

def V (z : ℝ × E) : E := D.b z • grad D.h D.U z

def T (z : ℝ × E) : ℝ × E := ((D.n z)⁻¹,0)

def L (z : ℝ × E) : ℝ × E := ((D.n z)⁻¹,D.V z)

def B (z : ℝ × E) : ℝ × E := ((D.n z)⁻¹,-D.V z)

theorem T_eq (z : ℝ × E) : D.T z = NormalFoliation.normal D.n z := by
  simp [T,NormalFoliation.normal,time,Prod.smul_mk]

theorem L_eq (z : ℝ × E) : D.L z = D.T z + space (D.V z) := by
  simp [T,space,L]

theorem B_eq (z : ℝ × E) : D.B z = D.T z - space (D.V z) := by
  simp [T,space,B]

theorem TU_negative (hz : z ∈ D.W) : D.TU z < 0 := D.negative z hz

theorem b_pos (hz : z ∈ D.W) : 0 < D.b z := neg_pos.mpr (inv_neg''.mpr (D.TU_negative hz))

theorem T_smooth : ContDiffOn ℝ ∞ D.T D.W :=
  D.block.reciprocal_smooth.prodMk contDiffOn_const

theorem TU_smooth : ContDiffOn ℝ ∞ D.TU D.W :=
  D.block.reciprocal_smooth.mul
    ((D.smooth.fderiv_of_isOpen D.isOpen (by simp)).clm_apply contDiffOn_const)

theorem b_smooth : ContDiffOn ℝ ∞ D.b D.W :=
  (D.TU_smooth.inv (fun _ hz => (D.TU_negative hz).ne)).neg

theorem log_smooth : ContDiffOn ℝ ∞ (Real.log ∘ D.b) D.W :=
  D.b_smooth.log (fun _ hz => (D.b_pos hz).ne')

variable [FiniteDimensional ℝ E]

theorem grad_smooth : ContDiffOn ℝ ∞ (grad D.h D.U) D.W :=
  D.block.inverse_smooth.clm_apply
    ((D.smooth.fderiv_of_isOpen D.isOpen (by simp)).clm_comp contDiffOn_const)

theorem V_smooth : ContDiffOn ℝ ∞ D.V D.W := D.b_smooth.smul D.grad_smooth

theorem L_smooth : ContDiffOn ℝ ∞ D.L D.W :=
  D.block.reciprocal_smooth.prodMk D.V_smooth

theorem B_smooth : ContDiffOn ℝ ∞ D.B D.W :=
  D.block.reciprocal_smooth.prodMk D.V_smooth.neg

/-- The lapse-normalized first vector is the negative direction in a
Lorentz orthonormal basis. -/
theorem lorentzian (hz : z ∈ D.W) :
    ∃ b : Basis (Fin 4) ℝ (ℝ × E), b 0 = D.T z ∧ Observer.LorentzFrame (D.g z).toBilinForm b 0 := by
  obtain ⟨e,he⟩ := exists_ortho_frame (B := (D.h z).toBilinForm)
    (D.block.spatial_symm hz) (D.block.spacelike _ hz) D.dimension
  let t := Units.mk0 (D.n z)⁻¹ (inv_ne_zero (D.block.positive _ hz).ne')
  let b := (OrientedVolume.timeFirst e).unitsSMul (fun i => if i = 0 then t else 1)
  have ht : b 0 = NormalFoliation.normal D.n z := by
    rw [show b = _ from rfl,Basis.unitsSMul_apply,OrientedVolume.timeFirst_zero,if_pos rfl]
    rfl
  have hs (i : Fin 3) : b i.succ = space (e i) := by
    rw [show b = _ from rfl,Basis.unitsSMul_apply,OrientedVolume.timeFirst_succ,
      if_neg (Fin.succ_ne_zero i),one_smul]
    rfl
  refine ⟨b,ht.trans (D.T_eq z).symm,fun i j => ?_⟩
  change D.g z (b i) (b j) = _
  induction i using Fin.cases <;> induction j using Fin.cases
  · simpa only [ht,if_true] using D.block.normal_unit hz
  · simp [ht,hs,D.block.orthogonal hz,Ne.symm (Fin.succ_ne_zero _)]
  · rw [D.block.ambient.symm z hz]
    simp [ht,hs,D.block.orthogonal hz]
  · rename_i i j
    rw [hs,hs,D.block.space_space hz,if_neg (Fin.succ_ne_zero i)]
    simp only [Fin.succ_inj]
    exact he i j

end Box
end Curvature.Optical.CutAmbient
