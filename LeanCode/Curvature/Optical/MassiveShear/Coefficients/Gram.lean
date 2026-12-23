import Curvature.Alignment.MatrixRoots
import Curvature.Optical.MassiveShear.Coefficients.Second

/-!
# The metric and the frame of the cuts in the optical chart

For `st:fd116-1:coefficients`. The columns `Y_i` are the last two columns of `C`, and
`γ_{ij} = g(Y_i,Y_j)` stays in a compact set of positive matrices. The matrix `G = γ^{-1/2}` is
formed with the positive symmetric inverse root, so `γ-I` and `G-I` have order `1/2`, and the
frame vectors `E_a = Σ_iY_iG_{ia}` are orthonormal arrays of order zero.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear

open Alignment.MatrixRoots (cone interval invRoot root root_unique root_sq root_pos invRoot_pos
  invRoot_smooth isOpen_cone subset_cone compact)
open Angular (Space)
open AngularGeometry (innerForm)
open _root_.Curvature.Chart (Form)
open Einstein (Mat Sym)
open Parabolic.Graph.Coefficient (project project_eq)
open Sharp (X)
open Sobolev (axis)

/-- The Gram matrix of a form on the plane in the coordinate axes. -/
def gramL : Form X →L[ℝ] Sym 2 := (project 2).comp (LinearMap.toContinuousLinearMap
  { toFun := fun A => (Matrix.of fun i j => A (axis i) (axis j) : Mat 2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl })

/-- The columns of a matrix as plane vectors. -/
def colL (a : Fin 2) : Mat 2 →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun M => ∑ i, M i a • (axis i : X)
    map_add' := fun M M' => by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun c M => by
      simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }

theorem colL_apply (a : Fin 2) (M : Mat 2) : colL a M = ∑ i, M i a • (axis i : X) := rfl

theorem colL_one (a : Fin 2) : colL a 1 = axis a := by
  rw [colL_apply]
  simp [Matrix.one_apply]

section Forms

variable {A : Form X} (hA : ∀ v w, A v w = A w v)
include hA

theorem gramL_val : (gramL A).val = Matrix.of fun i j => A (axis i) (axis j) :=
  project_eq (Matrix.ext fun _ _ => hA _ _)

/-- The Gram matrix represents the form. -/
theorem gramL_quadratic (v : X) : v.ofLp ⬝ᵥ (gramL A).val *ᵥ v.ofLp = A v v := by
  rw [gramL_val hA]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,Fin.sum_univ_two,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem gramL_mem {c : ℝ} (hc : ∀ v, c⁻¹ * ‖v‖^2 ≤ A v v ∧ A v v ≤ c * ‖v‖^2) :
    gramL A ∈ interval 2 c⁻¹ c := fun v => by
  have h := gramL_quadratic hA v
  exact ⟨(hc v).1.trans_eq h.symm,h.trans_le (hc v).2⟩

/-- The columns of the inverse root are orthonormal. -/
theorem root_ortho (hG : gramL A ∈ cone 2) (a b : Fin 2) :
    A (colL a (invRoot (gramL A))) (colL b (invRoot (gramL A))) = if a = b then 1 else 0 := by
  set G := invRoot (gramL A) with hGdef
  have hR : IsUnit (root (gramL A)).val.det :=
    (show (root (gramL A)).val.PosDef from root_pos hG).det_pos.ne'.isUnit
  have hs : G.transpose = G := (Matrix.isHermitian_iff_isSymm.mp (invRoot_pos hG).isHermitian)
  have h₁ : G.transpose * (gramL A).val * G = 1 := by
    rw [hs,← root_sq hG,sq,hGdef,invRoot,← mul_assoc,Matrix.nonsing_inv_mul _ hR,one_mul,
      Matrix.mul_nonsing_inv _ hR]
  have h₂ := congrFun (congrFun h₁ a) b
  rw [Matrix.one_apply] at h₂
  rw [← h₂,gramL_val hA,colL_apply,colL_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Fin.sum_univ_two,map_add,
    map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

end Forms

theorem inner_symm (v w : X) : innerForm X v w = innerForm X w v := real_inner_comm w v

theorem gramL_inner : (gramL (innerForm X)).val = 1 := by
  rw [gramL_val inner_symm]
  refine Matrix.ext fun i j => ?_
  change ⟪(axis i : X),(axis j : X)⟫ = _
  rw [Matrix.one_apply]
  have h := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i j
  rwa [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply] at h

/-- The flat inverse root is the identity. -/
theorem invRoot_inner : invRoot (gramL (innerForm X)) = 1 := by
  have h := root_unique (G := gramL (innerForm X)) (Q := 1) Matrix.PosDef.one
    (by rw [one_pow,gramL_inner])
  rw [invRoot,← h,inv_one]

/-- The columns of the flat inverse differential preserve the inner product. -/
theorem Patch.frameT_inner (P : Patch) (ϑ : X) (v w : X) :
    ⟪P.frameT ϑ (0,v),P.frameT ϑ (0,w)⟫ = ⟪v,w⟫ := by
  have h : ⟪v,w⟫ = v 0 * w 0 + v 1 * w 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [mul_comm]
  rw [P.frameT_apply,P.frameT_apply,h]
  simp only [zero_smul,zero_add,Fin.sum_univ_two,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,P.e_ortho]
  simp only [if_true,Fin.isValue,zero_ne_one,one_ne_zero,if_false,mul_one,mul_zero,add_zero,
    zero_add]
  ring

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The columns `Y = D_yx` of the inverse differential. -/
def columnA (z : ℝ × Space × X) : X →L[ℝ] Space := (G.invC P z).comp (.inr ℝ ℝ X)

/-- The metric `γ(v,w) = g(Yv,Yw)` of the cut in the coordinates `y`. -/
def gammaA (z : ℝ × Space × X) : Form X :=
  (G.metricA z).bilinearComp (G.columnA P z) (G.columnA P z)

/-- The matrix `G = γ^{-1/2}`. -/
def rootA (z : ℝ × Space × X) : Mat 2 := invRoot (gramL (G.gammaA P z))

/-- The coordinates `(G_{ia})_i` of the frame vector `E_a`. -/
def frameA (a : Fin 2) (z : ℝ × Space × X) : X := colL a (G.rootA P z)

/-- The frame vector `E_a = Σ_iY_iG_{ia}` in Cartesian coordinates. -/
def screenA (a : Fin 2) (z : ℝ × Space × X) : Space := G.columnA P z (G.frameA P a z)

variable {G} {z : ℝ × Space × X}

section Both

variable (h : G.Exterior) (hc : G.Coordinates)

theorem metricA_symm (hz : z ∈ (G.box P.toWindow).dom) (v w : Space) :
    G.metricA z v w = G.metricA z w v := (G.slab.riemannian z.1 hz.1).symm z.2.1 v w

theorem gammaA_symm (hz : z ∈ (G.box P.toWindow).dom) (v w : X) :
    G.gammaA P z v w = G.gammaA P z w v := metricA_symm P hz _ _

include h hc

/-- The columns are flat up to order `3/2`. -/
theorem Exterior.columnA_sub : Symbol (G.box P.toWindow) (3/2)
    fun z => G.columnA P z - (P.frameT z.2.2).comp (.inr ℝ ℝ X) :=
  (((hc.invC_sub P h).clm_comp (Symbol.constant (F := X →L[ℝ] ℝ × X) (.inr ℝ ℝ X))).cast
    (by norm_num)).congr fun _ _ => ContinuousLinearMap.ext fun _ => rfl

theorem Exterior.columnA_zero : Symbol (G.box P.toWindow) 0 (G.columnA P) :=
  ((hc.invC_zero P h).clm_comp (Symbol.constant (F := X →L[ℝ] ℝ × X) (.inr ℝ ℝ X))).cast
    (by norm_num)

/-- The columns are tangent to the cut. -/
theorem Exterior.map_column (hz : z ∈ (G.box P.toWindow).dom) (v : X) :
    sx (G.mapA P) z (G.columnA P z v) = (0,v) := hc.map_invC P h hz (0,v)

/-- `γ` is uniformly comparable to the identity. -/
theorem Exterior.gamma_range : ∃ c : ℝ, 1 ≤ c ∧ ∀ z ∈ (G.box P.toWindow).dom, ∀ v : X,
    c⁻¹ * ‖v‖^2 ≤ G.gammaA P z v v ∧ G.gammaA P z v v ≤ c * ‖v‖^2 := by
  obtain ⟨Λ,h₁,hΛ⟩ := h.pinched
  obtain ⟨K,h₂,hK⟩ := hc.map_bilipschitz P h
  have hp : 0 < Λ := one_pos.trans_le h₁
  have hk : 0 < K := two_pos.trans_le h₂
  refine ⟨Λ * K^2,one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ (by linarith)),
    fun z hz v => ?_⟩
  have hg := hΛ z.1 hz.1 z.2.1
  have hd := hK z hz
  set w := G.columnA P z v with hw
  have h₃ : sx (G.mapA P) z w = (0,v) := h.map_column P hc hz v
  have hn : ‖((0,v) : ℝ × X)‖ = ‖v‖ := by simp [Prod.norm_def]
  have h₄ : ‖v‖ ≤ K * ‖w‖ := by
    have h₅ := hd.1 w
    rwa [h₃,hn] at h₅
  have h₅ : ‖w‖ ≤ K * ‖v‖ := by
    have h₆ := hd.2 w
    rwa [h₃,hn] at h₆
  change _ ≤ G.metricA z w w ∧ G.metricA z w w ≤ _
  constructor
  · refine le_trans ?_ (hg.2 w)
    rw [mul_inv,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp).le
    rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg v) h₄ 2
  · refine (le_abs_self _).trans (((G.metricA z).le_opNorm₂ w w).trans ?_)
    rw [mul_assoc,mul_assoc,← sq,← mul_pow]
    exact mul_le_mul hg.1 (pow_le_pow_left₀ (norm_nonneg w) h₅ 2) (sq_nonneg _) hp.le

/-- `γ-I` has order `1/2`. -/
theorem Exterior.gammaA_sub :
    Symbol (G.box P.toWindow) (1/2) fun z => G.gammaA P z - innerForm X := by
  have hO : Symbol (G.box P.toWindow) 0 fun z => (P.frameT z.2.2).comp (.inr ℝ ℝ X) :=
    Symbol.angle (f := fun ϑ => (P.frameT ϑ).comp (.inr ℝ ℝ X))
      (P.frameT_smooth.clm_comp contDiffOn_const)
  have hY := h.columnA_zero P hc
  have hD := (h.columnA_sub P hc)
  have h₁ := (h.metric_sub P.toWindow).pullback hY hY
  have hI : Symbol (G.box P.toWindow) 0 fun _ => innerForm Space := Symbol.constant _
  have h₂ := (((hI.clm_comp hD).flip.clm_comp hY).flip).mono (s' := 1/2) (by norm_num)
  have h₃ := (((hI.clm_comp hO).flip.clm_comp hD).flip).mono (s' := 1/2) (by norm_num)
  refine ((h₁.add h₂).add h₃).congr fun z hz => ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change G.metricA z (G.columnA P z v) (G.columnA P z w) - ⟪v,w⟫ =
    (G.metricA z (G.columnA P z v) (G.columnA P z w) - ⟪G.columnA P z v,G.columnA P z w⟫) +
      ⟪G.columnA P z v - P.frameT z.2.2 (0,v),G.columnA P z w⟫ +
      ⟪P.frameT z.2.2 (0,v),G.columnA P z w - P.frameT z.2.2 (0,w)⟫
  rw [inner_sub_left,inner_sub_right,P.frameT_inner]
  ring

theorem Exterior.gammaA_zero : Symbol (G.box P.toWindow) 0 (G.gammaA P) :=
  (h.gammaA_sub P hc).of_sub (by norm_num) (Symbol.constant _)

theorem Exterior.gram_cone (hz : z ∈ (G.box P.toWindow).dom) :
    gramL (G.gammaA P z) ∈ cone 2 := by
  obtain ⟨c,h₁,hr⟩ := h.gamma_range P hc
  exact subset_cone 2 (inv_pos.mpr (one_pos.trans_le h₁))
    (gramL_mem (gammaA_symm P hz) (hr z hz))

/-- `G-I` has order `1/2`. -/
theorem Exterior.rootA_sub : Symbol (G.box P.toWindow) (1/2) fun z => G.rootA P z - 1 := by
  obtain ⟨c,h₁,hr⟩ := h.gamma_range P hc
  have hp : 0 < c := one_pos.trans_le h₁
  have hI (v : X) : c⁻¹ * ‖v‖^2 ≤ innerForm X v v ∧ innerForm X v v ≤ c * ‖v‖^2 := by
    change _ ≤ ⟪v,v⟫ ∧ ⟪v,v⟫ ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ h₁),
      le_mul_of_one_le_left (sq_nonneg _) h₁⟩
  have h₂ := (h.gammaA_sub P hc).post gramL
  refine (Symbol.comp_sub (f := invRoot) (isOpen_cone 2)
    (compact 2 (inv_pos.mpr hp) ((inv_le_one_of_one_le₀ h₁).trans h₁))
    (subset_cone 2 (inv_pos.mpr hp)) (invRoot_smooth 2) ((h.gammaA_zero P hc).post gramL)
    (Symbol.constant (gramL (innerForm X))) (fun z hz => gramL_mem (gammaA_symm P hz) (hr z hz))
    (fun _ _ => gramL_mem inner_symm hI) (h₂.congr fun z _ => (map_sub gramL _ _).symm)).congr
      fun z _ => ?_
  rw [invRoot_inner]
  rfl

theorem Exterior.rootA_zero : Symbol (G.box P.toWindow) 0 (G.rootA P) :=
  (h.rootA_sub P hc).of_sub (by norm_num) (Symbol.constant 1)

theorem Exterior.frameA_sub (a : Fin 2) :
    Symbol (G.box P.toWindow) (1/2) fun z => G.frameA P a z - axis a :=
  ((h.rootA_sub P hc).post (colL a)).congr fun z _ => by
    have h₁ := (colL a).map_sub (G.rootA P z) 1
    rw [colL_one] at h₁
    exact h₁.symm

theorem Exterior.frameA_zero (a : Fin 2) : Symbol (G.box P.toWindow) 0 (G.frameA P a) :=
  (h.rootA_zero P hc).post (colL a)

/-- The frame vectors `E_a` have order zero. -/
theorem Exterior.screenA_zero (a : Fin 2) : Symbol (G.box P.toWindow) 0 (G.screenA P a) :=
  ((h.columnA_zero P hc).clm_apply (h.frameA_zero P hc a)).cast (by norm_num)

/-- The frame is orthonormal. -/
theorem Exterior.frame_ortho (hz : z ∈ (G.box P.toWindow).dom) (a b : Fin 2) :
    G.gammaA P z (G.frameA P a z) (G.frameA P b z) = if a = b then 1 else 0 :=
  root_ortho (gammaA_symm P hz) (h.gram_cone P hc hz) a b

end Both

end Geometry
end Curvature.Optical.MassiveShear
