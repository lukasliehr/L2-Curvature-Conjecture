import Curvature.Extension.Classical.Residual.Formula
import Curvature.Extension.Classical.Products.Strong
import Curvature.Extension.Classical.Products.Pair

/-!
# Quadratic remainders in the enhanced source space

The estimates are only asserted on the correction slice of the input
ball. A product of two first-order fields or of a second-order and a
zeroth-order field lies in the sum of L¹ and weighted L² norms required
in Lemma 42.5. Both inputs vanish at the origin and have bounded first
derivatives throughout the parameter ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def Quadratic (u : Input → Z E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ball (0 : Input) τ, y.snd = 0 →
    plus (u y) ≤ ENNReal.ofReal (C * ‖y‖ ^ 2)

namespace Quadratic

variable {u v : Input → Z E}

theorem congr (hu : Quadratic u) (he : ∀ y : Input, y.snd = 0 → u y = v y) :
    Quadratic v := by
  obtain ⟨C, hC, h⟩ := hu
  exact ⟨C, hC, fun y hy h₀ => (congrArg plus (he y h₀)).symm.trans_le (h y hy h₀)⟩

theorem zero : Quadratic (fun _ => (0 : Z E)) :=
  ⟨0, le_rfl, fun _ _ _ => by rw [plus_zero]; exact zero_le⟩

theorem add (hu : Quadratic u) (hv : Quadratic v) :
    Quadratic (fun y => u y + v y) := by
  obtain ⟨C, hC, h⟩ := hu
  obtain ⟨D, hD, h'⟩ := hv
  refine ⟨C+D, add_nonneg hC hD, fun y hy h₀ => ?_⟩
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (plus_add _ _).trans (add_le_add (h y hy h₀) (h' y hy h₀))

theorem sub (hu : Quadratic u) (hv : Quadratic v) :
    Quadratic (fun y => u y - v y) := by
  obtain ⟨C, hC, h⟩ := hu
  obtain ⟨D, hD, h'⟩ := hv
  refine ⟨C+D, add_nonneg hC hD, fun y hy h₀ => ?_⟩
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (plus_sub _ _).trans (add_le_add (h y hy h₀) (h' y hy h₀))

theorem smul (hu : Quadratic u) (c : ℝ) :
    Quadratic (fun y => c • u y) := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨|c| * C, by positivity, fun y hy h₀ => ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
  exact (plus_smul c _).trans (mul_le_mul_right (h y hy h₀) _)

theorem map (hu : Quadratic u) (L : E →L[ℝ] F) :
    Quadratic (fun y => mapZ L (u y)) := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨‖L‖ * C, by positivity, fun y hy h₀ => ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
  exact (plus_map L _).trans (mul_le_mul_right (h y hy h₀) _)

theorem sum {ι : Type*} [Fintype ι] {w : ι → Input → Z E} (h : ∀ i, Quadratic (w i)) :
    Quadratic (fun y => ∑ i, w i y) := by
  unfold Quadratic at h
  choose C hC hC' using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun y hy h₀ => ?_⟩
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hC i) (sq_nonneg _))]
  exact (plus_sum _ _).trans (Finset.sum_le_sum fun i _ => hC' i y hy h₀)

private theorem pair_estimate {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a : Input → U} {b : Input → V}
    (ha : Regular τ a) (hb : Regular τ b) (B : U → V → Z G)
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v,
      plus (B u v) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖) :
    Quadratic (fun y => B (a y) (b y)) := by
  obtain ⟨C, hC, h⟩ := hB
  obtain ⟨D, hD, h₁⟩ := ha.norm_le τ_pos
  obtain ⟨A, hA, h₂⟩ := hb.norm_le τ_pos
  refine ⟨C*D*A, by positivity, fun y hy _ => ?_⟩
  apply (h _ _).trans
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * (D * ‖y‖) * (A * ‖y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h₁ y hy) hC) (h₂ y hy)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem prodTT {u : Input → T E} {v : Input → T F}
    (hu : Regular τ u) (hv : Regular τ v) (B : E →L[ℝ] F →L[ℝ] G) :
    Quadratic (fun y => mulTT B (u y) (v y)) :=
  pair_estimate hu hv (fun a b => mulTT B a b) (plus_mulTT B)

theorem prodAZ {u : Input → A E} {v : Input → Z F}
    (hu : Regular τ u) (hv : Regular τ v) (B : E →L[ℝ] F →L[ℝ] G) :
    Quadratic (fun y => mulAZ B (u y) (v y)) :=
  pair_estimate hu hv (fun a b => mulAZ B a b) (plus_mulAZ B)

end Quadratic

def Matches (u v : Input → Z E) : Prop := Quadratic (fun y => u y - v y)

namespace Matches

variable {u v a b : Input → Z E}

theorem remainder (h : Matches u v) : Quadratic (fun y => u y - v y) := h

theorem refl (u : Input → Z E) : Matches u u :=
  Quadratic.zero.congr fun _ _ => (sub_self _).symm

theorem of_quad (h : Quadratic u) : Matches u (fun _ => 0) :=
  h.congr fun _ _ => (sub_zero _).symm

theorem add (h : Matches u v) (h' : Matches a b) :
    Matches (fun y => u y + a y) (fun y => v y + b y) :=
  (h.remainder.add h'.remainder).congr fun _ _ => by dsimp only; abel

theorem sub (h : Matches u v) (h' : Matches a b) :
    Matches (fun y => u y - a y) (fun y => v y - b y) :=
  (h.remainder.sub h'.remainder).congr fun _ _ => by dsimp only; abel

theorem add_quad (h : Matches u v) (h' : Quadratic a) :
    Matches (fun y => u y + a y) v :=
  (h.remainder.add h').congr fun _ _ => by dsimp only; abel

theorem sub_quad (h : Matches u v) (h' : Quadratic a) :
    Matches (fun y => u y - a y) v :=
  (h.remainder.sub h').congr fun _ _ => by dsimp only; abel

theorem smul (h : Matches u v) (r : ℝ) :
    Matches (fun y => r • u y) (fun y => r • v y) :=
  (h.remainder.smul r).congr fun _ _ => smul_sub _ _ _

theorem sum {ι : Type*} [Fintype ι] {u v : ι → Input → Z E}
    (h : ∀ i, Matches (u i) (v i)) :
    Matches (fun y => ∑ i, u i y) (fun y => ∑ i, v i y) :=
  (Quadratic.sum (w := fun i y => u i y - v i y) (fun i => (h i).remainder)).congr
    fun _ _ => Finset.sum_sub_distrib _ _

theorem map (h : Matches u v) (L : E →L[ℝ] F) :
    Matches (fun y => mapZ L (u y)) (fun y => mapZ L (v y)) :=
  (h.remainder.map L).congr fun _ _ => map_sub _ _ _

end Matches
end Curvature.Extension.Classical.Residual
