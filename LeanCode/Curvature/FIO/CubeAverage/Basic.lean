import Curvature.Calculus.Volume
import Curvature.Initial.ScalarAssembly.Frequency

/-!
# Translates of a frequency cube

Lemma 26.5 (`fio:cubes`). Use a jointly Borel indicator of the
closed cube, for both frequency and centre. A cube that escapes
the cutoff ball has a full enclosing ball away from zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.FIO.CubeAverage
open Initial.Bounds (D)
open Initial.ScalarAssembly (Mask)

def cube (L : ℝ) (z : X) :=
  Volume.box (fun i => z i - L/2) (fun i => z i + L/2)

theorem mem_cube {L : ℝ} {z ξ : X} :
    ξ ∈ cube L z ↔ ∀ i, |ξ i - z i| ≤ L/2 := by
  unfold cube Volume.box
  simp only [mem_setOf_eq,abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem mem_swap {L : ℝ} {z ξ : X} : ξ ∈ cube L z ↔ z ∈ cube L ξ := by
  rw [mem_cube,mem_cube]
  exact forall_congr' fun i => by rw [abs_sub_comm]

theorem joint (L : ℝ) : IsClosed {p : X × X | p.2 ∈ cube L p.1} := by
  rw [show {p : X × X | p.2 ∈ cube L p.1} =
    ⋂ i : Fin 3, {p : X × X | |p.2 i - p.1 i| ≤ L/2} by ext p; simp [mem_cube]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem measurable_cube (L : ℝ) (z : X) : MeasurableSet (cube L z) :=
  ((joint L).preimage (continuous_const.prodMk continuous_id :
    Continuous (fun ξ : X => (z,ξ)))).measurableSet

variable {L : ℝ} (hL : 0 ≤ L)

include hL in
theorem volume_cube (z : X) : volume.real (cube L z) = L ^ 3 := by
  have he (i : Fin 3) : z i - L/2 ≤ z i + L/2 := by linarith
  have hv := (Volume.box_volume (a := fun i => z i - L/2)
    (b := fun i => z i + L/2) he).2.2.2.2.1
  refine hv.trans ?_
  simp [show ∀ x : ℝ, x + L/2 - (x - L/2) = L by intro x; ring]

include hL in
theorem cube_subset (z : X) : cube L z ⊆ closedBall z (√3 * L) := by
  intro ξ hξ
  rw [mem_closedBall,dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine le_trans (b := ∑ _ : Fin 3, L^2) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((mem_cube.mp hξ i).trans (by linarith)) _

theorem convex_cube (L : ℝ) (z : X) : Convex ℝ (cube L z) := by
  intro u hu v hv a b ha hb he i
  have h₁ := hu i
  have h₂ := hv i
  change z i - L/2 ≤ a * u i + b * v i ∧ a * u i + b * v i ≤ z i + L/2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h₁.1 ha,mul_le_mul_of_nonneg_left h₂.1 hb,
      congrArg (· * (z i - L/2)) he]
  · nlinarith only [mul_le_mul_of_nonneg_left h₁.2 ha,mul_le_mul_of_nonneg_left h₂.2 hb,
      congrArg (· * (z i + L/2)) he]

include hL

theorem segment_subset (z : X) {ξ : X} (hξ : ξ ∈ cube L z) :
    segment ℝ z ξ ⊆ cube L z :=
  (convex_cube L z).segment_subset (mem_cube.mpr fun i => by simp; positivity) hξ

theorem dichotomy (z : X) {N : ℝ} (hN : 4 * √3 * L ≤ N) :
    cube L z ⊆ closedBall 0 N ∨ ∀ ξ ∈ closedBall z (√3 * L), N / 2 ≤ ‖ξ‖ := by
  by_cases hh : cube L z ⊆ closedBall 0 N
  · exact Or.inl hh
  obtain ⟨u,hu,ho⟩ := Set.not_subset.mp hh
  have hb := mem_closedBall.mp (cube_subset hL z hu)
  have he := not_le.mp (mt mem_closedBall.mpr ho)
  refine Or.inr fun ξ hξ => ?_
  have hd := mem_closedBall.mp hξ
  have ht := dist_triangle u ξ 0
  rw [dist_zero_right,dist_zero_right] at ht
  rw [dist_zero_right] at he
  rw [dist_comm ξ z] at hd
  linarith only [ht,hb,hd,dist_triangle u z ξ,hN,he]

omit hL in
theorem mask (L : ℝ) (z : X) : Mask ((cube L z).indicator (fun _ => 1)) where
  measurable := measurable_const.indicator (measurable_cube L z)
  range ξ := by by_cases h : ξ ∈ cube L z <;> simp [h]

def cut (L : ℝ) (z : X) (f : D) : D := (mask L z).op f

omit hL in
theorem cut_ae (L : ℝ) (z : X) (f : D) :
    ⇑(cut L z f).val =ᵐ[volume] (cube L z).indicator (⇑f.val) := by
  filter_upwards [(mask L z).op_ae f] with ξ he
  rw [cut,he]
  by_cases h : ξ ∈ cube L z <;> simp [h]

end Curvature.FIO.CubeAverage
