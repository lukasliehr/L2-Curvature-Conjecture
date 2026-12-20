import Curvature.Algebra.Blocks

/-!
# Linearity of the fixed frame operations

The bilinear maps of Definition 122.3 act on arbitrary arrays, even when
those arrays occur as summands of a Weyl input in Lemma 122.6.
-/

noncomputable section

namespace Curvature

theorem PairSkew.add {ι : Type*} {U V : FourArray ι} (h : PairSkew U) (g : PairSkew V) :
    PairSkew (U + V) where
  first i j k l := by
    simp only [Pi.add_apply, h.first i j, g.first i j, neg_add]
  second i j k l := by
    simp only [Pi.add_apply, h.second i j k l, g.second i j k l, neg_add]

theorem PairSkew.smul {ι : Type*} {U : FourArray ι} (h : PairSkew U) (r : ℝ) :
    PairSkew (r • U) where
  first i j k l := by simp only [Pi.smul_apply, h.first i j, smul_neg]
  second i j k l := by simp only [Pi.smul_apply, h.second i j k l, smul_neg]

namespace WeylArray

theorem IsWeyl.add {U V : Components} (hu : IsWeyl U) (hv : IsWeyl V) :
    IsWeyl (U + V) where
  toPairSkew := hu.toPairSkew.add hv.toPairSkew
  exchange a b c d := by
    simp only [Pi.add_apply, hu.exchange a b c d, hv.exchange a b c d]
  cyclic a b c d := by
    simp only [Pi.add_apply]
    linarith only [hu.cyclic a b c d, hv.cyclic a b c d]
  trace b d := by
    simp only [ricci, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hu.trace b d) (hv.trace b d)).trans (zero_add _)

/-! ## Contractions as bilinear maps -/

def metricBLinear (g : Matrix Slot Slot ℝ) : Components →ₗ[ℝ] Components →ₗ[ℝ] Components := by
  refine LinearMap.mk₂ ℝ (metricB g) ?_ ?_ ?_ ?_
  all_goals
    intro x y z
    funext a b c d
    simp only [metricB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  all_goals
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring

def metricMLinear (g : Matrix Slot Slot ℝ) : Components →ₗ[ℝ] Components →ₗ[ℝ] Components := by
  refine LinearMap.mk₂ ℝ (metricM g) ?_ ?_ ?_ ?_
  all_goals
    intro x y z
    funext a b c d
    simp only [metricM, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  all_goals
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring

def swapLast : Components →ₗ[ℝ] Components where
  toFun U a b c d := U a b d c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def metricPLinear (g : Matrix Slot Slot ℝ) : Components →ₗ[ℝ] Components →ₗ[ℝ] Components :=
  -metricBLinear g + (2 : ℝ) • (metricMLinear g - (metricMLinear g).compr₂ swapLast)

def metricSymPLinear (g : Matrix Slot Slot ℝ) : Components →ₗ[ℝ] Components →ₗ[ℝ] Components :=
  (1 / 2 : ℝ) • (metricPLinear g + (metricPLinear g).flip)

theorem metricBLinear_apply (g : Matrix Slot Slot ℝ) (U V : Components) :
    metricBLinear g U V = metricB g U V := rfl

theorem metricMLinear_apply (g : Matrix Slot Slot ℝ) (U V : Components) :
    metricMLinear g U V = metricM g U V := rfl

theorem metricPLinear_apply (g : Matrix Slot Slot ℝ) (U V : Components) :
    metricPLinear g U V = metricP g U V := rfl

theorem metricSymPLinear_apply (g : Matrix Slot Slot ℝ) (U V : Components) :
    metricSymPLinear g U V = metricSymP g U V := by
  funext a b c d
  change (1 / 2 : ℝ) * (metricP g U V a b c d + metricP g V U a b c d) = _
  unfold metricSymP
  ring

@[simp] theorem BLinear_apply (U V : Components) :
    metricBLinear lorentz U V = B U V := metricB_lorentz U V

@[simp] theorem PLinear_apply (U V : Components) :
    metricPLinear lorentz U V = P U V := metricP_lorentz U V

theorem B_add_left (U V F : Components) : B (U + V) F = B U F + B V F := by
  simpa only [BLinear_apply, LinearMap.add_apply] using
    LinearMap.congr_fun (map_add (metricBLinear lorentz) U V) F

theorem B_add_right (U V F : Components) : B U (V + F) = B U V + B U F := by
  simpa only [BLinear_apply] using map_add (metricBLinear lorentz U) V F

theorem P_add_left (U V F : Components) : P (U + V) F = P U F + P V F := by
  simpa only [PLinear_apply, LinearMap.add_apply] using
    LinearMap.congr_fun (map_add (metricPLinear lorentz) U V) F

theorem P_add_right (U V F : Components) : P U (V + F) = P U V + P U F := by
  simpa only [PLinear_apply] using map_add (metricPLinear lorentz U) V F

/-! ## The projection is linear on all arrays -/

theorem W_add (A D A' D' : Block) :
    W (A + A') (D + D') = W A D + W A' D' := by
  apply table_ext (W_skew _ _) ((W_skew _ _).add (W_skew _ _))
  all_goals intro i j; simp only [Pi.add_apply, W_tt, W_ts, W_st, W_ss, Matrix.add_apply, neg_add]

theorem W_smul (r : ℝ) (A D : Block) : W (r • A) (r • D) = r • W A D := by
  apply table_ext (W_skew _ _) ((W_skew _ _).smul r)
  all_goals intro i j; simp [Pi.smul_apply]

theorem traceFree_add (A D : Block) : traceFree (A + D) = traceFree A + traceFree D := by
  apply Matrix.ext
  intro i j
  simp only [traceFree, Matrix.trace_add, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

theorem traceFree_smul (r : ℝ) (A : Block) : traceFree (r • A) = r • traceFree A := by
  apply Matrix.ext
  intro i j
  simp only [traceFree, Matrix.trace_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem project_add (U V : Components) : project (U + V) = project U + project V := by
  have hs : S (U + V) = S U + S V := by
    funext a b c d
    simp only [S, Pi.add_apply]
    ring
  have he (A D : Components) : E (A + D) = E A + E D := rfl
  have hh (A D : Components) : H (A + D) = H A + H D := rfl
  simp only [project, hs, he, hh, traceFree_add, W_add]

theorem project_smul (r : ℝ) (U : Components) : project (r • U) = r • project U := by
  have hs : S (r • U) = r • S U := by
    funext a b c d
    simp only [S, Pi.smul_apply, smul_eq_mul]
    ring
  have he (A : Components) : E (r • A) = r • E A := rfl
  have hh (A : Components) : H (r • A) = r • H A := rfl
  simp only [project, hs, he, hh, traceFree_smul, W_smul]

def projectLinear : Components →ₗ[ℝ] Components where
  toFun := project
  map_add' := project_add
  map_smul' := project_smul

theorem project_B_comm (U V : Components) : project (B U V) = project (B V U) := by
  unfold project
  rw [S_B_comm U V]

/-- Expansion in the first factor is valid without Weyl hypotheses. -/
theorem project_B_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Components) (V : Components) :
    project (B (∑ i ∈ s, c i • F i) V) = ∑ i ∈ s, c i • project (B (F i) V) := by
  have eq := map_sum (projectLinear.comp ((metricBLinear lorentz).flip V))
    (fun i => c i • F i) s
  simp only [map_smul, LinearMap.comp_apply, LinearMap.flip_apply, BLinear_apply] at eq
  exact eq

end WeylArray
end Curvature
