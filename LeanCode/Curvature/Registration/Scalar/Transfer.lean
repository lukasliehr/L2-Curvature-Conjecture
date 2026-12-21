import Curvature.Registration.Scalar.Uniqueness
import Curvature.Registration.Scalar.Smooth

/-!
# From a product chart to geometric terminal data and equations

Use the frame inverse to interpret the four transported columns as
one ambient linear map. The equation for this map holds on all
subsegments, for every smooth field along the line. The lapse factors
in the time column cancel when testing on the future unit normal.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    {T : ℝ} {Y₀ Y₁ : N → Target} {A : Target → Target}
    {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {Z : Domain → State} (P : NormalLapse.Product (V := X) I g J t F)

local notation "D" => 𝓘(ℝ,Target)

def chartLapse (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (F : ℝ × N → M) (χ : OpenPartialHomeomorph N X) (z : Domain) :=
  lapse I g t (F (z.1,χ.symm z.2))

def column (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (F : ℝ × N → M) (χ : OpenPartialHomeomorph N X) (Z : Domain → State)
    (x : N) (s : ℝ) : TangentSpace I (F (s,x)) →L[ℝ] Target :=
  (Z (s,χ x)).2.comp (frame I g t F χ s x).inverse

variable (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source)

include P hχ hx

theorem column_frame (hs : s ∈ J.carrier) (w : Domain) :
    column I g t F χ Z x s (frame I g t F χ s x w) = (Z (s,χ x)).2 w := by
  rw [column,ContinuousLinearMap.comp_apply,(frame_invertible P hχ hs hx).inverse_apply_self]

theorem column_time (hs : s ∈ J.carrier) :
    column I g t F χ Z x s (normal I g t (F (s,x))) =
      (chartLapse I g t F χ (s,χ x))⁻¹ • (Z (s,χ x)).2 (1,0) := by
  rw [← column_frame P hχ hx hs,frame_time,normalVelocity,map_smul,chartLapse,χ.left_inv hx,
    inv_smul_smul₀ (lapse_pos (P.timelike _)).ne']

theorem column_line {U : Set ℝ} (hU : U ⊆ J.carrier) (hs : s ∈ U)
    (hu : UniqueDiffWithinAt ℝ U s)
    (hd : HasDerivWithinAt (fun r => Z (r,χ x))
      (rhs (chartLapse I g t F χ) (connection I g F J t χ) A B (s,χ x) (Z (s,χ x))) U s) :
    LineAt P.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => (Z (r,χ x)).1) (column I g t F χ Z x) A B U s := by
  have h := hU hs
  have hv : lapse I g t (F (s,x)) • A (column I g t F χ Z x s (normal I g t (F (s,x)))) =
      velocity (chartLapse I g t F χ) A (s,χ x) (Z (s,χ x)) := by
    rw [column_time P hχ hx h,velocity,chartLapse,χ.left_inv hx]
  unfold LineAt
  dsimp only
  rw [hv]
  refine ⟨first_derivative hd,?_⟩
  intro W hW
  have hw := inverse_differentiable P hχ hx hU hs (mem_extChartAt_source _)
    ((hW _ (mem_extChartAt_source _)).differentiableWithinAt (by simp))
  rw [inverse_alongD P hχ hx hU hs hu hw.hasDerivWithinAt,column_frame P hχ hx h]
  exact along_vector hd hw.hasDerivWithinAt

theorem column_terminal (hT : T ∈ J.carrier) (h₀ : ContMDiff S D ∞ Y₀)
    (he : Z (T,χ x) = terminal (chartLapse I g t F χ) T (Y₀ ∘ χ.symm) (Y₁ ∘ χ.symm) (χ x)) :
    (Z (T,χ x)).1 = Y₀ x ∧
    column I g t F χ Z x T (normal I g t (F (T,x))) = Y₁ x ∧
    ∀ v, column I g t F χ Z x T (mfderiv S I (fun q => F (T,q)) x v) = mvfderiv S Y₀ x v := by
  refine ⟨?_,?_,?_⟩
  · rw [he]; exact congrArg Y₀ (χ.left_inv hx)
  · rw [column_time P hχ hx hT,he,terminal_time,Function.comp_apply,χ.left_inv hx,chartLapse,
      χ.left_inv hx,inv_smul_smul₀ (lapse_pos (P.timelike _)).ne']
  · intro v
    obtain ⟨u,rfl⟩ := (Atlas.differential hχ hx).symm.surjective v
    erw [Atlas.differential_symm_apply,← frame_space, column_frame P hχ hx hT,he,terminal_space]
    have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
      (by simp)
    have hd := mfderiv_comp (χ x) (h₀.mdifferentiable (by simp) _) hi
    rw [mfderiv_eq_fderiv,χ.left_inv hx] at hd
    rw [hd]
    rfl

end Curvature.Registration.Scalar
