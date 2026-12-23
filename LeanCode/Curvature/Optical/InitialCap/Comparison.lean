import Curvature.Optical.InitialCap.Frame
import Curvature.Optical.Planar.Besov

/-!
# Uniform frame bounds and norm comparisons on a static plane

For `st:fd096-3:frame`. The mean value inequality on the interval of
matrices gives the uniform bound on the frame. The constant extension of
the plane satisfies the assumptions for the interpolation and heat norm
comparisons with a constant depending only on the bound for the metric.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X Cutoff)
open Sharp.Frame (Leaf)
open Sharp.Euclidean (realSize)
open Heat (Profiles)
open Heat.Plane (Comparable Mat)
open Sobolev (axis L2Class classicalGradient)
open Bootstrap
open CutTrace (listSize)
open Planar.Bands (fixedHeat fixedRealFourier)
open Alignment.MatrixRoots (cone interval invRoot subset_cone compact isOpen_cone invRoot_smooth)
open Parabolic.Graph.Coefficient (project project_eq)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 700000

theorem convex_interval (n : ℕ) (m M : ℝ) : Convex ℝ (interval n m M) := by
  intro A hA B hB a b ha hb hab v
  have he : v.ofLp ⬝ᵥ (a • A + b • B).val *ᵥ v.ofLp =
      a * (v.ofLp ⬝ᵥ A.val *ᵥ v.ofLp) + b * (v.ofLp ⬝ᵥ B.val *ᵥ v.ofLp) := by
    change v.ofLp ⬝ᵥ (a • A.val + b • B.val) *ᵥ v.ofLp = _
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (hA v).1 ha
  have h₂ := mul_le_mul_of_nonneg_left (hB v).1 hb
  have h₃ := mul_le_mul_of_nonneg_left (hA v).2 ha
  have h₄ := mul_le_mul_of_nonneg_left (hB v).2 hb
  constructor
  · calc _ = a * (m*‖v‖^2) + b * (m*‖v‖^2) := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add h₁ h₂
  · calc _ ≤ a * (M*‖v‖^2) + b * (M*‖v‖^2) := add_le_add h₃ h₄
      _ = _ := by rw [← add_mul,hab,one_mul]

open scoped MatrixOrder in
theorem invRoot_id : invRoot (project 2 (1 : Mat)) = 1 := by
  have hs : (project 2 (1 : Mat)).val = 1 := project_eq Matrix.isSymm_one
  have hc : project 2 (1 : Mat) ∈ cone 2 := by
    change (project 2 (1 : Mat)).val.PosDef
    rw [hs]
    exact Matrix.PosDef.one
  rw [Alignment.MatrixRoots.invRoot_eq hc,hs,inv_one,CFC.sqrt_one]

/-- The Lipschitz bound for the inverse square root at the identity. -/
theorem root_distance (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Comparable M) (y : X),
    ‖Root.matrix P y - 1‖ ≤ C * ‖P.matrix y - 1‖ := by
  by_cases hM : 1 ≤ M
  swap
  · exact ⟨0,le_rfl,fun P => (hM P.one_le).elim⟩
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hK := compact 2 (inv_pos.mpr hp) (hi.trans hM)
  have hs := subset_cone 2 (M := M) (inv_pos.mpr hp)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (((invRoot_smooth 2).continuousOn_fderiv_of_isOpen (isOpen_cone 2) (by simp)).mono hs)
  have h₁ : project 2 (1 : Mat) ∈ interval 2 M⁻¹ M := by
    intro v
    rw [show (project 2 (1 : Mat)).val = 1 from project_eq Matrix.isSymm_one,one_mulVec,
      show v.ofLp ⬝ᵥ v.ofLp = ‖v‖^2 by
        rw [EuclideanSpace.real_norm_sq_eq,dotProduct]
        exact Finset.sum_congr rfl fun _ _ => (sq _).symm]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) hi,le_mul_of_one_le_left (sq_nonneg _) hM⟩
  refine ⟨|B| * ‖project 2‖,by positivity,fun P y => ?_⟩
  have hh := (convex_interval 2 M⁻¹ M).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := invRoot)
    (C := |B|) (fun G hG => ((invRoot_smooth 2).contDiffAt ((isOpen_cone 2).mem_nhds
      (hs hG))).differentiableAt (by simp)) (fun G hG => (hB G hG).trans (le_abs_self B)) h₁
    (gram_mem P y)
  rw [invRoot_id,← gram_project,← map_sub] at hh
  rw [mul_assoc]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left ((project 2).le_opNorm _)
    (abs_nonneg _)))
  rw [gram_project]
  exact le_rfl

section Family
variable {ι : Type*} {η : ι → ℝ} {M : ℝ} {P : ι → Comparable M}
    (h : Half η (fun i y => fderiv ℝ (P i).matrix y)) (hη : ∀ i, 0 ≤ η i)
    (hT : ∃ T : ℝ, ∀ i, η i ≤ T)

theorem root_sup {P : Comparable M} {C : ℝ}
    (h : ∀ y, ‖Root.matrix P y - 1‖ ≤ C * ‖P.matrix y - 1‖) :
    eLpNorm (fun y => Root.matrix P y - 1) ⊤ volume ≤
      ENNReal.ofReal C * eLpNorm (fun y => P.matrix y - 1) ⊤ volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h) _

theorem gradient_eq (G : X → Mat) (y : X) :
    ‖classicalGradient G y‖ ≤ √2 * ‖fderiv ℝ G y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,mul_pow,Real.sq_sqrt (by norm_num),Fin.sum_univ_two]
  have hh (i : Fin 2) : ‖fderiv ℝ G y (axis i)‖ ≤ ‖fderiv ℝ G y‖ := by
    simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ G y).le_opNorm (axis i)
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hh 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hh 1) 2
  exact (add_le_add h₀ h₁).trans_eq (two_mul _).symm

theorem gradient_two {G : X → Mat} {b : ℝ}
    (h : eLpNorm (fderiv ℝ G) 2 volume ≤ ENNReal.ofReal b) :
    eLpNorm (classicalGradient G) 2 volume ≤ ENNReal.ofReal (√2*b) := by
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (gradient_eq G)) 2).trans
    (mul_le_mul_right h _)

include h hη hT in
/-- The coordinate quantities of a family of planes, linearly in its size
once the metrics are close to the flat metric at the same rate. -/
theorem coordinate_family {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (hs : ∀ i y, ‖(P i).matrix y - 1‖ ≤ ε i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Root.coordinate (P i) ≤ ENNReal.ofReal (C * (ε i + η i)) := by
  obtain ⟨A,hA,ha⟩ := root_distance M
  obtain ⟨B,hB,hb⟩ := (matrix_tame h hη hT).slope.lp hη
  obtain ⟨D,hD,hd⟩ := (root_tame h hη hT).slope.lp hη
  obtain ⟨E,hE,he⟩ := initial_bound h hη hT
  refine ⟨1 + A + √2*B + √2*D + E,by positivity,fun i => ?_⟩
  have hr : (Root.plane (P i)).frame = Root.matrix (P i) := funext (Root.transition (P i))
  have h₁ : eLpNorm (fun y => (P i).matrix y - 1) ⊤ volume ≤ ENNReal.ofReal (ε i) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall (hs i))
  have h₂ := (root_sup (ha (P i))).trans (mul_le_mul_right h₁ (ENNReal.ofReal A))
  rw [← ENNReal.ofReal_mul hA] at h₂
  have h₃ := gradient_two (hb i).1
  have h₄ := gradient_two (hd i).1
  rw [Root.coordinate,Massive.Plane.deviation,hr]
  have h₀ := hε i
  have h₀' := hη i
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) (he i)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity)
    (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have p₁ := mul_nonneg hA h₀'
  have p₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hB) h₀
  have p₃ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hD) h₀
  have p₄ := mul_nonneg hE h₀
  nlinarith only [p₁,p₂,p₃,p₄,h₀,h₀']

end Family

section Static
variable {M : ℝ}

/-- The planes in the hypothesis of the lemma. -/
def Static (M : ℝ) := {P : Comparable M // listSize (1/2) (slopes P.matrix) ≤ ENNReal.ofReal M}

namespace Static

def level (P : Static M) : ℝ := (listSize (1/2) (slopes P.val.matrix)).toReal

theorem level_nonneg (P : Static M) : 0 ≤ P.level := ENNReal.toReal_nonneg

theorem level_eq (P : Static M) :
    ENNReal.ofReal P.level = listSize (1/2) (slopes P.val.matrix) :=
  ENNReal.ofReal_toReal (P.property.trans_lt ENNReal.ofReal_lt_top).ne

theorem level_le (P : Static M) : P.level ≤ M :=
  ENNReal.toReal_le_of_le_ofReal P.val.pos.le P.property

theorem half : Half (level (M := M)) (fun P y => fderiv ℝ P.val.matrix y) :=
  slopes_half (fun P => matrix_smooth P.val) level_nonneg fun P => (level_eq P).symm.le

theorem distance (P : Static M) (y : X) : ‖P.val.matrix y - 1‖ ≤ √((2:ℕ):ℝ) * M + √2 := by
  refine (norm_sub_le _ _).trans (add_le_add (matrix_norm P.val y) (le_of_eq ?_))
  rw [Matrix.frobenius_norm_def]
  simp [Matrix.one_apply,Real.sqrt_eq_rpow]

end Static

/-- The first two estimates of the lemma. The constant depends only on the
bound `M` for the metric. -/
theorem frame_estimates (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ P : Comparable M,
    listSize (1/2) (slopes P.matrix) ≤ ENNReal.ofReal M →
      eLpNorm (fun y => Root.matrix P y - 1) ⊤ volume ≤
        ENNReal.ofReal C * eLpNorm (fun y => P.matrix y - 1) ⊤ volume ∧
      listSize (1/2) (slopes (Root.matrix P)) + Root.initial P ≤
        ENNReal.ofReal C * listSize (1/2) (slopes P.matrix) := by
  obtain ⟨A,hA,ha⟩ := root_distance M
  have hT : ∃ T : ℝ, ∀ P : Static M, P.level ≤ T := ⟨M,Static.level_le⟩
  obtain ⟨B,hB,hb⟩ := half_slopes (root_tame Static.half Static.level_nonneg hT).slope
  obtain ⟨D,hD,hd⟩ := initial_bound (M := M) Static.half Static.level_nonneg hT
  refine ⟨A+B+D+1,by positivity,fun P hP => ⟨(root_sup (ha P)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hB,hD])) _),?_⟩⟩
  let S : Static M := ⟨P,hP⟩
  have hl := S.level_nonneg
  have hs := add_le_add (hb S) (hd S)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hs
  refine hs.trans ?_
  change _ ≤ _ * listSize (1/2) (slopes S.val.matrix)
  rw [← S.level_eq,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hA hl,hl])

/-- A leaf with the sharp trace and density bounds on the same frame. -/
theorem static_leaf (M : ℝ) : ∃ K : ℝ, M ≤ K ∧ ∀ P : Comparable M,
    listSize (1/2) (slopes P.matrix) ≤ ENNReal.ofReal M →
      ∃ L : Leaf K, L.density ∧ L.P.g = P.g ∧ L.e = Root.frame P := by
  have hT : ∃ T : ℝ, ∀ P : Static M, P.level ≤ T := ⟨M,Static.level_le⟩
  by_cases hM : 1 ≤ M
  swap
  · exact ⟨M,le_rfl,fun P => (hM P.one_le).elim⟩
  have hc : 0 ≤ √((2:ℕ):ℝ) * M + √2 := by positivity
  obtain ⟨C,hC,hh⟩ := coordinate_family (M := M) Static.half Static.level_nonneg hT
    (ε := fun _ => √((2:ℕ):ℝ) * M + √2) (fun _ => hc) Static.distance
  let K₀ := M + C*(√((2:ℕ):ℝ) * M + √2 + M)
  have hK : M ≤ K₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨Root.cost K₀,hK.trans (Root.le_cost K₀),fun P hP => ?_⟩
  let S : Static M := ⟨P,hP⟩
  let Q := enlarge P hK
  have hq : Root.coordinate Q ≤ ENNReal.ofReal (K₀*1) := by
    refine (hh S).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_one]
    have hl := mul_le_mul_of_nonneg_left S.level_le hC
    dsimp only [K₀]
    linarith only [hl,hM]
  let A := Root.constant Q ⟨zero_le_one,le_rfl⟩ hq
  exact ⟨A.initialLeaf,Root.constant_density Q ⟨zero_le_one,le_rfl⟩ hq 0 ⟨le_rfl,zero_le_one⟩,
    rfl,rfl⟩

end Static
end Curvature.Optical.InitialCap
