import Curvature.Sequence.Bundle.Tensorial
import Curvature.Sequence.Bundle.RateRegular
import Curvature.Sequence.Bundle.Coordinates

/-!
# The induced connection on ordered covariant tensors

Definition 8.7. Every local test gives the same value as the fields
chosen in the preferred chart. The derivative is again smooth, and
its leading slot is included in the connection at the next order.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Atlas Function

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {D : CovariantDerivative 𝓘(ℝ,E) A V}
variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {U : Field E V i} (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

variable (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O)

include hp in
theorem derivative_apply (v : TangentSpace I p) (Y : Fin i → Vector E M)
    (hY : ∀ j, SmoothOn (Y j) O) :
    derivative hg D hU ho p (Fin.cons v (fun j => Y j p)) = rate hg D U p v Y := by
  rw [derivative_formula hg D hU ho hp,Fin.cons_zero]
  let S := O ∩ (chartAt E p).source
  have hw : IsOpen S := ho.inter (chartAt E p).open_source
  have hs : S ⊆ O := inter_subset_left
  apply rate_congr hg D (hU.mono hs) hw ⟨hp,mem_chart_source E p⟩ v
    (fun j => (extend_smooth _).mono inter_subset_right) (fun j => (hY j).mono hs)
  intro j
  rw [extend_at,Fin.cons_succ]

include hp in
theorem derivative_eval (Y : Fin (i+1) → Vector E M)
    (hY : ∀ j, SmoothOn (Y j) O) :
    eval (derivative hg D hU ho) Y p =
      rate hg D U p (Y 0 p) (fun j => Y j.succ) := by
  have hh := derivative_apply hg D hU ho hp (Y 0 p) (fun j => Y j.succ) (fun j => hY _)
  have he : Fin.cons (Y 0 p) (fun j : Fin i => Y j.succ p) = (fun j => Y j p) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he] at hh
  exact hh

include hp in
theorem derivative_restrict {W : Set M} (hs : W ⊆ O) (hw : IsOpen W) (hw' : p ∈ W) :
    derivative hg D (hU.mono hs) hw p = derivative hg D hU ho p := by
  ext v
  rw [derivative_formula hg D _ _ hw',derivative_formula hg D _ _ hp]

theorem derivative_regular (hD : Current.SmoothConnection D) :
    Regular A ∞ O (derivative hg D hU ho) := by
  intro W hs hw Y hY
  have hh := rate_regular hg D hD (hU.mono hs) hw (hY 0) (fun j => hY (Fin.succ j))
  apply hh.congr
  intro p hp
  apply congrArg (TotalSpace.mk' A p)
  unfold eval
  rw [← derivative_restrict hg D hU ho (hs hp) hs hw hp]
  exact derivative_eval hg D (hU.mono hs) hw hp Y hY

include hp in
theorem derivative_scalar {s : ∀ p : M, V p}
    (hs : ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞ (T% s) O) (v : TangentSpace I p) :
    derivative hg D ((regular_scalar ho).mpr hs) ho p ![v] = D s p v := by
  rw [derivative_formula hg D _ _ hp,rate_scalar]
  rfl

include hp in
theorem derivative_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (b : Basis ι ℝ E) (a : ι) (J : Fin i → ι) :
    inChart b χ (derivative hg D hU ho) (Fin.cons a J) p =
      D (inChart b χ U J) p (constantField χ (b a) p) -
        ∑ j : Fin i, ∑ k, b.dualBasis k (Chart.christoffel (coefficients χ g)
          (χ p) (b a) (b (J j))) • inChart b χ U (update J j k) p := by
  have hw := ho.inter χ.open_source
  have hs : O ∩ χ.source ⊆ O := inter_subset_left
  let Y := fun j : Fin (i+1) => constantField χ (b ((Fin.cons a J : Fin (i+1) → ι) j))
  have hy : ∀ j, SmoothOn (Y j) (O ∩ χ.source) :=
    fun _ => (constantField_smooth hχ _).mono inter_subset_right
  have hh := derivative_eval hg D (hU.mono hs) hw ⟨hp,hx⟩ Y hy
  simp only [Y,Fin.cons_zero,Fin.cons_succ] at hh
  rw [← rate_coordinates hg D hχ hx]
  unfold inChart eval
  rw [← derivative_restrict hg D hU ho hp hs hw ⟨hp,hx⟩]
  exact hh

end Curvature.Sequence.Bundle
