import Curvature.Geometry.NormalFoliation.Norm

/-!
# Normal-coordinate foliation

In every spatial basis the zero-shift connection has the six groups
of coefficients of `st:geometry:foliation-christoffel-lemma`. The time
direction is the first factor of the model. The scalar identities
follow from the full-vector formulas, which also give the acceleration.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
include B

theorem christoffel_entries (hz : z ∈ U) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (i j l : ι) :
    (christoffel g z (time E) (time E)).1 = (n z)⁻¹ * fderiv ℝ n z (time E) ∧
    (christoffel g z (time E) (space (b i))).1 = (n z)⁻¹ * fderiv ℝ n z (space (b i)) ∧
    (christoffel g z (space (b i)) (space (b j))).1 = -(n z)⁻¹ * k n g z (b i) (b j) ∧
    dual b i (christoffel g z (time E) (time E)).2 =
      n z * ∑ a, (gram (h z) b)⁻¹ i a * fderiv ℝ n z (space (b a)) ∧
    dual b i (christoffel g z (time E) (space (b j))).2 =
      -n z * ∑ a, (gram (h z) b)⁻¹ i a * k n g z (b a) (b j) ∧
    dual b i (christoffel g z (space (b j)) (space (b l))).2 =
      dual b i (sliceGamma h z (b j) (b l)) := by
  rw [← B.grad_coordinate hz b i,← B.shape_coordinate hz b i]
  simp only [B.gamma_time_time hz,B.gamma_time_space hz,B.gamma_space_space hz]
  simp only [
    normal, time, space, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.snd_add,
    Prod.snd_sub,Prod.smul_snd,smul_zero,smul_eq_mul,mul_one,mul_zero,
    add_zero,zero_add,sub_zero,zero_sub,map_smul,map_neg]
  exact ⟨mul_comm _ _,mul_comm _ _,by ring,rfl,by rw [dual_apply,neg_mul],trivial⟩

end Curvature.NormalFoliation.Block
