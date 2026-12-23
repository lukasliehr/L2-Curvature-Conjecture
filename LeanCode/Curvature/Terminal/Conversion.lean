import Curvature.Terminal.Comparability
import Curvature.Terminal.Conversion.Step

/-!
# Tangential conversion of the ambient jets

Lemma `st:terminal-all:conversion`. A word of coordinate derivatives of
the curvature components equals the corresponding entry of the ambient
jet plus a sum of products of degree `j+2` with at least two factors. Each
differentiation in the slice frame replaces its slot corrections at once
by their coordinate products. The list and the constant depend on the
order alone. A factor `a` stands for `(∂^{a_ν} C)_{I_ν}`, with the word
of length `a_ν` and the component `I_ν` of the first-order array.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Calculus.ProductDerivative (Index Expression HasExpansion Data ordered step)
open Harmonic.ExteriorChart.Orders (Terms Valid Box cost cost_nonneg)
open DivCurl (TimeOrientation MaximalVacuum)
open RicciCoordinates (part)
open Weighted (StringIndex)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

/-- The Euclidean length of all ordered derivatives of order `a`. -/
def derivativeLength {ι : Type*} [Fintype ι] (u : X → ι → ℝ) (a : ℕ) (x : X) : ℝ :=
  magnitude fun i : ι × StringIndex a => word u a x i.1 i.2

namespace Conversion

/-- The slots of the leading term. New derivatives occupy the first slots. -/
def prefixed : (L : List Index) → RIndex → Fin (4+L.length) → Slot
  | [], a => a
  | i::L, a => Fin.cons i.succ (prefixed L a)

/-- All correction products for an ordered word. -/
def remainder : List Index → RIndex → Expression
  | [], _ => 0
  | i::L, a => step i (remainder L a) + correction L.length (prefixed L a) i

theorem remainder_mixed (L : List Index) (a : RIndex) :
    Mixed (L.length+2) 2 (remainder L a) := by
  induction L with
  | nil => exact .zero
  | cons i L ih => exact (ih.differentiate i).add (correction_mixed _ _ _)

variable {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    {χ : OpenPartialHomeomorph M X}

local notation "G₀" => metric (g := g) (j := j) χ
local notation "K₀" => second h χ

section
variable (hc : χ ∈ maximalAtlas I ∞ M)
include hc

/-- The exact identity for an ordered word of derivatives. -/
theorem derivative_word (L : List Index) (a : RIndex) {p : M} (hp : p ∈ χ.source) :
    ordered L (fun x => curvature h χ x a) (χ p) =
      frameEntry h χ L.length (prefixed L a) (χ p) + remainder L a G₀ K₀ (χ p) := by
  induction L generalizing p with
  | nil => exact (add_zero _).symm
  | cons i L ih =>
    have hy := χ.map_source hp
    have hn := χ.open_target.mem_nhds hy
    have he : ordered L (fun x => curvature h χ x a) =ᶠ[𝓝 (χ p)]
        frameEntry h χ L.length (prefixed L a) + remainder L a G₀ K₀ := by
      filter_upwards [hn] with y hy
      obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
      exact ih hq
    have h₁ : DifferentiableAt ℝ (frameEntry h χ L.length (prefixed L a)) (χ p) :=
      ((frameEntry_smooth h _ _ hc).contDiffAt hn).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (remainder L a G₀ K₀) (χ p) :=
      (((remainder_mixed L a).smooth (chart_data h χ hc)).contDiffAt hn).differentiableAt
        (by simp)
    rw [Calculus.ProductDerivative.ordered_cons,part,he.fderiv_eq]
    refine (Calculus.ProductDerivative.part_add h₁ h₂ i).trans ?_
    rw [frame_step h _ _ hc hp i,add_assoc]
    exact congrArg _ (add_comm _ _)

end

private theorem abs_le_magnitude {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) :
    |u i| ≤ magnitude u := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun l => u l ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

private theorem magnitude_le_sum {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    magnitude u ≤ ∑ i, |u i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |u i|) (fun _ _ => abs_nonneg _)

private theorem entry_le (A : Block) (i l : Fin 3) : |A i l| ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun m => ∑ k, A m k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem entry_box {A : Block} (h : ‖A - 1‖ ≤ 1) (i l : Fin 3) : |A i l| ≤ 2 := by
  have h₁ : |(1 : Block) i l| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have h₂ := (entry_le (A - 1) i l).trans h
  have he : A i l = (A - 1) i l + (1 : Block) i l := by rw [Matrix.sub_apply]; ring
  rw [he]
  linarith [abs_add_le ((A - 1) i l) ((1 : Block) i l)]

/-- The leading entry is a component of the ambient jet. -/
theorem leading_bound (hc : χ ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ χ.source)
    (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4) (q : ℕ) (w : Fin (4+q) → Slot) :
    |frameEntry h χ q w (χ p)| ≤ (2:ℝ) ^ (((4+q : ℕ):ℝ)/2) * h.WLength q p := by
  letI := tangent_finite J (j p)
  rw [frameEntry_apply h q w hc hp]
  refine (abs_le_magnitude (fun a : Fin (4+q) → Slot => Tensor.covariantEquiv _ _ (h.W q p)
    (chartFrame (j := j) (T := T) hc hp ∘ a)) w).trans ?_
  have hh := (tensor_comparison h hc hp hm (h.W q p)).1
  have hs : (2:ℝ) ^ (((4+q : ℕ):ℝ)/2) * (2:ℝ) ^ (-((4+q : ℕ):ℝ)/2) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero _
  have ht := mul_le_mul_of_nonneg_left hh
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (((4+q : ℕ):ℝ)/2))
  rw [← mul_assoc,hs,one_mul] at ht
  exact ht

end Conversion

open Conversion

/-- The conversion with one finite list and one constant for each order.
Every product in the list has degree `j+2` and at least two factors. -/
theorem conversion (q : ℕ) : ∃ (C : ℝ) (L : Terms), 0 < C ∧ Valid (q+2) L ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {m : ℕ} {η : ℝ},
      Setting h χ m η → q ≤ m → η ≤ threshold → ∀ x ∈ ball (0:X) 3,
        derivativeLength (curvature h χ) q x ≤ C * h.WLength q (χ.symm x) +
          C * cost L (metric (g := g) (j := j) χ) (second h χ) x := by
  let ι := RIndex × StringIndex q
  have hd (i : ι) : Mixed (q+2) 2 (remainder (List.ofFn i.2) i.1) :=
    (remainder_mixed _ _).cast (by rw [List.length_ofFn])
  obtain ⟨L,B,hB,hL,hb⟩ := Mixed.uniform hd
  let A : ℝ := (2:ℝ) ^ (((4+q : ℕ):ℝ)/2)
  have hA : 0 < A := Real.rpow_pos_of_pos two_pos _
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n*(A+B)+1,L,by positivity,hL,?_⟩
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ m η S _ hη x hx
  have hy : x ∈ χ.target := S.target (ball_subset_closedBall hx)
  have hm := metric_near S hη hx
  have hD := chart_data h χ S.chart
  have hu : IsUnit (metric (g := g) (j := j) χ x).det :=
    isUnit_iff_ne_zero.mpr (hD.positive x hy).det_pos.ne'
  have hi := (inverse_bound hu hm).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  rw [χ.left_inv hp]
  have hW : 0 ≤ h.WLength q p := Real.sqrt_nonneg _
  have hc := cost_nonneg L (metric (g := g) (j := j) χ) (second h χ) (χ p)
  have hs (i : ι) : |word (curvature h χ) q (χ p) i.1 i.2| ≤ A * h.WLength q p +
      B * cost L (metric (g := g) (j := j) χ) (second h χ) (χ p) := by
    have he := derivative_word h S.chart (List.ofFn i.2) i.1 hp
    have hw : word (curvature h χ) q (χ p) i.1 i.2 =
        ordered (List.ofFn i.2) (fun x => curvature h χ x i.1) (χ p) := rfl
    rw [hw,he]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hb i hD hy
      (entry_box (hi.trans (by norm_num))) (entry_box (hm.trans (by norm_num)))))
    exact (leading_bound h S.chart hp hm _ _).trans_eq (by rw [List.length_ofFn])
  refine (magnitude_le_sum _).trans ((Finset.sum_le_sum fun i _ => hs i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change n * _ ≤ _
  nlinarith [mul_nonneg hn (mul_nonneg hB hW),mul_nonneg hn (mul_nonneg hA.le hc)]

end Curvature.Terminal
