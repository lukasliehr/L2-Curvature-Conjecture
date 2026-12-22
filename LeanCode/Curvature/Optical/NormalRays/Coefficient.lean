import Curvature.Optical.NormalData
import Curvature.Einstein.Matrix

/-!
# Coefficient of the normal Hamiltonian

For `st:fd031-1:quadratic-symbol` work in the Euclidean operator
norm throughout. The open inverse locus gives the required local
extensions, and the spectral bounds apply at the two included caps.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical

namespace NormalBounds

variable (B : NormalBounds)

def lower := B.m^2 / B.M
def upper := B.M^2 / B.m
def q₁ := 2*B.M*B.B₁/B.m + B.M^2*B.B₁/B.m^2
def q₂ := 2*(B.B₁^2 + B.M*B.B₂)/B.m + 4*B.M*B.B₁^2/B.m^2 +
  B.M^2*(B.B₂/B.m^2 + 2*B.B₁^2/B.m^3)

theorem M_pos : 0 < B.M := B.lower_pos.trans_le B.ordered
theorem lower_positive : 0 < B.lower := div_pos (pow_pos B.lower_pos _) B.M_pos
theorem upper_positive : 0 < B.upper := div_pos (pow_pos B.M_pos _) B.lower_pos

theorem q₁_nonneg : 0 ≤ B.q₁ := by
  have hm := B.lower_pos
  have hM := B.M_pos
  have h₁ := B.first_nonneg
  unfold q₁
  positivity

theorem q₂_nonneg : 0 ≤ B.q₂ := by
  have hm := B.lower_pos
  have hM := B.M_pos
  have h₁ := B.first_nonneg
  have h₂ := B.second_nonneg
  unfold q₂
  positivity

end NormalBounds

namespace NormalData

open Angular (Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

theorem bilinear_smul (a : ℝ) (A : Mat) (v w : Space) :
    bilinear (a • A) v w = a * bilinear A v w := by
  have he : op (a • A) w = a • op A w :=
    DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) a A) w
  rw [bilinear,bilinear,he,real_inner_smul_right]

theorem bilinear_symm {A : Mat} (ha : A.IsSymm) (v w : Space) :
    bilinear A v w = bilinear A w v := by
  rw [bilinear_eq,bilinear_eq,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ha.eq,
    dotProduct_comm]

theorem bilinear_le (A : Mat) (v w : Space) :
    |bilinear A v w| ≤ ‖v‖ * (‖A‖ * ‖w‖) := by
  rw [← op_norm]
  exact (abs_real_inner_le_norm v _).trans
    (mul_le_mul_of_nonneg_left ((op A).le_opNorm w) (norm_nonneg v))

variable {B : NormalBounds} (D : NormalData B) {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space)

theorem smooth_G : Slab.Smooth (Icc 0 B.L) D.G := by
  rintro ⟨r,y⟩ hz
  have hg := D.smooth_g (r,y) hz
  obtain ⟨ho,hs,_⟩ := Einstein.matrix_inverse_smooth (Fin 3)
  exact hg.postcomp hz ho (D.g_pos hz.1 y).det_pos.ne' hs

theorem smooth_Q : Slab.Smooth (Icc 0 B.L) D.Q := by
  intro z hz
  obtain ⟨U,u,ho,hm,hu,he⟩ := D.smooth_n z hz
  obtain ⟨V,v,hp,hn,hv,hf⟩ := D.smooth_G z hz
  refine ⟨U ∩ V,fun y => u y ^ 2 • v y,ho.inter hp,⟨hm,hn⟩,
    ((hu.mono inter_subset_left).pow 2).smul (hv.mono inter_subset_right),?_⟩
  exact (he.and hf).mono fun _ h => congrArg₂ (fun a b => a ^ 2 • b) h.1 h.2

include ht

theorem G_bounds (p : Space) :
    B.M⁻¹ * ‖p‖^2 ≤ bilinear (D.G (t,x)) p p ∧
      bilinear (D.G (t,x)) p p ≤ B.m⁻¹ * ‖p‖^2 := by
  rw [G,bilinear_eq]
  exact (positive_matrix_bounds (D.symmetric t ht x) B.lower_pos B.ordered
    (fun z => by simpa only [bilinear_eq] using D.metric t ht x z)).2.2 p

theorem G_norm : ‖D.G (t,x)‖ ≤ B.m⁻¹ := by
  rw [← op_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr B.lower_pos.le) fun p => ?_
  let w := D.raise t x p
  have hw : B.m * ‖w‖^2 ≤ ‖w‖ * ‖p‖ := by
    refine (D.metric t ht x w).1.trans ?_
    rw [bilinear,show op (D.g (t,x)) w = p from D.lower_raise ht x p]
    exact real_inner_le_norm _ _
  change ‖w‖ ≤ _
  rw [← div_eq_inv_mul,le_div_iff₀ B.lower_pos]
  rcases eq_or_ne w 0 with he|he
  · rw [he,norm_zero,zero_mul]; exact norm_nonneg _
  exact le_of_mul_le_mul_left (by nlinarith only [hw]) (norm_pos_iff.mpr he)

theorem Q_symmetric : (D.Q (t,x)).IsSymm :=
  (D.symmetric t ht x).inv.smul _

theorem Q_norm : ‖D.Q (t,x)‖ ≤ B.upper := by
  rw [Q,norm_smul,Real.norm_of_nonneg (sq_nonneg _),NormalBounds.upper,div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_left₀ (D.n_pos ht x).le (D.lapse t ht x).2 2)
    (D.G_norm ht x) (norm_nonneg _) (sq_nonneg _)

theorem Q_bounds (p : Space) :
    B.lower * ‖p‖^2 ≤ bilinear (D.Q (t,x)) p p ∧
      bilinear (D.Q (t,x)) p p ≤ B.upper * ‖p‖^2 := by
  have h₁ := pow_le_pow_left₀ B.lower_pos.le (D.lapse t ht x).1 2
  have h₂ := pow_le_pow_left₀ (D.n_pos ht x).le (D.lapse t ht x).2 2
  have h₃ : 0 ≤ B.M⁻¹ * ‖p‖^2 :=
    mul_nonneg (inv_nonneg.mpr B.M_pos.le) (sq_nonneg _)
  obtain ⟨h₄,h₅⟩ := D.G_bounds ht x p
  rw [Q,bilinear_smul,NormalBounds.lower,NormalBounds.upper,div_eq_mul_inv,div_eq_mul_inv,
    mul_assoc,mul_assoc (B.M^2)]
  exact ⟨mul_le_mul h₁ h₄ h₃ (sq_nonneg _),mul_le_mul h₂ h₅ (h₃.trans h₄) (sq_nonneg _)⟩

theorem rho_lower (p : Space) : √B.lower * ‖p‖ ≤ D.rho t x p := by
  have hh := Real.sqrt_le_sqrt (D.Q_bounds ht x p).1
  rwa [Real.sqrt_mul B.lower_positive.le,Real.sqrt_sq (norm_nonneg _)] at hh

theorem rho_pos {p : Space} (hp : p ≠ 0) : 0 < D.rho t x p :=
  (mul_pos (Real.sqrt_pos.mpr B.lower_positive) (norm_pos_iff.mpr hp)).trans_le
    (D.rho_lower ht x p)

end NormalData
end Curvature.Optical
