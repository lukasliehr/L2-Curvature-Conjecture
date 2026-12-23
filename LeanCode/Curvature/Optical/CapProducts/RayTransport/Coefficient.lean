import Curvature.Optical.Buffer.Angular.RayRecord
import Curvature.Optical.CapProducts.RayTransport.Lengths

/-!
# Pointwise bounds for the transport coefficients

For Lemma `st:fd136-5:transport-coefficients`. The normal and screen projections give
`a_ν = -d_νN_ν - κ̄_ν^♯`, and `|L_ν| = √2`. Hence the observer operator norm of `𝖡_ν` is at most
`|χ_ν| + |d_ν| + √2(|d_ν| + |κ̄_ν|)`. The remainder `R_{ων}` is quadratic in the increment
`N_ω - N_ν` up to the factor `χ_ω - χ_ν`.
-/

open Module Set Manifold
open scoped ContDiff Manifold
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (centreAccel centreAccel_pair normalGap transportEnd transportEnd_apply
  transportRemainder)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open FixedFace (vsize_nonneg vsize_smul vsize_add vsize_neg vsize_sub vsize_L vsize_N vsize_screen)
open PhaseSlab (chiV zetaV size size_nonneg vsize vsize_sq vsize_slice observer_split)

/-- The decomposition `(d log n - k(N,·))(X) = -d g(N,X) - U(X)` on slice vectors. -/
theorem jet_accel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : Jet V} (h : j.Laws)
    {X : V} (hX : j.g X j.T = 0) : j.dn X - j.k j.N X = -(j.d * j.g j.N X) - j.U X := by
  have h1 : X = j.proj X + j.g X j.N • j.N := by
    have h2 := Jet.Laws.split (j := j) X
    rwa [hX,zero_smul,sub_zero] at h2
  have h2 : j.dn X = j.v X + j.g X j.N * j.qn := by
    conv_lhs => rw [h1]
    rw [map_add,map_smul,smul_eq_mul]
    rfl
  have h3 : j.k j.N X = j.kappa X + j.g X j.N * j.delta := by
    conv_lhs => rw [h1]
    rw [map_add,map_smul,smul_eq_mul]
    rfl
  rw [h2,h3,h.symm j.N X,Jet.U_apply,Jet.d]
  ring

variable {S Λ₀ : ℝ} (B : BufferSlab S Λ₀) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ ν : Sphere)
include hp

theorem vsize_spatial_le (X : ℝ × Space) : vsize B.slab p (0,X.2) ≤ vsize B.slab p X := by
  refine Real.sqrt_le_sqrt ?_
  rw [observer_split B.slab hp,observer_split B.slab hp]
  have h : 0 ≤ (B.slab.n p)^2 * X.1 * X.1 := by
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  linarith

/-- The covector `g(a_ν,·)` in terms of the two centre fields. -/
theorem accel_centre (X : ℝ × Space) :
    |B.slab.metric p (0,centreAccel B.phase p ν) X| ≤
      (|B.dScalar ν p| + B.covLength p (B.kappaBar ν p)) * vsize B.slab p X := by
  have hj := B.phase.laws hp (mem_univ ν)
  have h1 : B.slab.metric p (0,centreAccel B.phase p ν) X =
      -(B.dScalar ν p * B.slab.metric p (B.phase.N p ν) (0,X.2)) - B.kappaBar ν p (0,X.2) := by
    have h2 : B.slab.metric p (0,centreAccel B.phase p ν) X =
        B.slab.metric p (0,centreAccel B.phase p ν) (0,X.2) := by
      rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice]
      ring
    have h3 : (B.phase.jet p ν).g (0,X.2) (B.phase.jet p ν).T = 0 := by
      rw [hj.symm]
      exact (PhaseSlab.T_pair B.slab hp _).trans (by rw [mul_zero,neg_zero])
    rw [h2,centreAccel_pair hp]
    exact jet_accel hj h3
  have h4 := vsize_spatial_le B hp X
  have h5 : |B.slab.metric p (B.phase.N p ν) (0,X.2)| ≤ vsize B.slab p X := by
    refine (metric_le B.slab hp _ _).trans ?_
    rwa [vsize_N hp (mem_univ ν),one_mul]
  have h6 : |B.kappaBar ν p (0,X.2)| ≤ B.covLength p (B.kappaBar ν p) * vsize B.slab p X := by
    have h7 := value_le B.slab hp (one (B.kappaBar ν p)) ![(0,X.2)]
    rw [Fin.prod_univ_one] at h7
    exact h7.trans (mul_le_mul_of_nonneg_left h4 (size_nonneg _ _))
  rw [h1,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ h6)
  rw [abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- The vector `χ_ν^♯Z`. -/
theorem chiV_le (Z : ℝ × Space) : vsize B.slab p (chiV B.phase p ν Z) ≤
    B.formLength p (B.chi ν p) * vsize B.slab p Z := by
  rw [chiV,vsize_dual B.slab hp]
  exact row_size B.slab hp _ Z

/-- The majorant of the operator norm of `𝖡_ν`. -/
def endBound (ν : Sphere) (p : ℝ × Space) : ℝ := B.formLength p (B.chi ν p) + |B.dScalar ν p| +
  √2 * (|B.dScalar ν p| + B.covLength p (B.kappaBar ν p))

omit hp in
theorem endBound_nonneg : 0 ≤ endBound B ν p :=
  add_nonneg (add_nonneg (size_nonneg _ _) (abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (abs_nonneg _) (size_nonneg _ _)))

theorem transportEnd_le (Z : ℝ × Space) : vsize B.slab p (transportEnd B.phase ν p Z) ≤
    endBound B ν p * vsize B.slab p Z := by
  obtain ⟨hn,hn'⟩ := B.lapse p.1 hp p.2
  have hn0 : 0 ≤ B.slab.n p := by linarith
  have h1 := chiV_le B hp ν Z
  have h2 := accel_centre B hp ν Z
  have h0 := vsize_nonneg B.slab (p := p) Z
  rw [transportEnd_apply,vsize_smul B.slab hp,abs_of_nonneg hn0]
  refine (mul_le_of_le_one_left (vsize_nonneg _ _) hn').trans ?_
  refine (vsize_add B.slab hp _ _).trans ?_
  refine (add_le_add (vsize_sub B.slab hp _ _) le_rfl).trans ?_
  rw [vsize_neg B.slab hp,vsize_smul B.slab hp,vsize_smul B.slab hp,vsize_L hp (mem_univ ν),
    endBound,add_mul,add_mul]
  refine add_le_add (add_le_add h1 le_rfl) ?_
  calc
    _ ≤ (|B.dScalar ν p| + B.covLength p (B.kappaBar ν p)) * vsize B.slab p Z * √2 :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The bound `‖𝖡_ν‖ ≤ |χ_ν| + |d_ν| + √2(|d_ν| + |κ̄_ν|)` of the observer operator norm. -/
theorem opSize_transportEnd : opSize B.slab p (transportEnd B.phase ν p) ≤ endBound B ν p :=
  opSize_le (endBound_nonneg B ν) (transportEnd_le B hp ν)

end Curvature.Optical.CapProducts
