import Curvature.Geometry.AlongMap.Identities

/-! # The finite-component interpretation of the along-map derivative -/

open Filter Set IsManifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.AlongMap

open Chart Atlas

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : P → E} {s t a x : P} {ι : Type*}

theorem RegularAt.part_add (hf : RegularAt a f x) (hg : RegularAt a g x) :
    part a (f+g) =ᶠ[𝓝 x] part a f + part a g := by
  filter_upwards [hf.diff,hg.diff] with y hy hy'
  exact (line_add hy.hasLineDerivAt hy'.hasLineDerivAt).lineDeriv

theorem MixedAt.add (hf : MixedAt s t f x) (hg : MixedAt s t g x) :
    MixedAt s t (f+g) x :=
  ⟨hf.left.add hg.left,hf.right.add hg.right,
    (hf.left_right.add hg.left_right).congr (hf.right.part_add hg.right),
    (hf.right_left.add hg.right_left).congr (hf.left.part_add hg.left)⟩

theorem mixed_zero (s t x : P) : MixedAt s t (0 : P → E) x := by
  have hh (a : P) : RegularAt a (0 : P → E) x := of_contDiffAt a contDiffAt_const
  have h (a : P) : part a (0 : P → E) = 0 := by
    funext y
    exact (show HasLineDerivAt ℝ (0 : P → E) (0:E) y a from hasDerivAt_const _ _).lineDeriv
  refine ⟨hh _,hh _,?_,?_⟩ <;> rw [h] <;> exact hh _

variable [Fintype ι] [FiniteDimensional ℝ E] (b : Basis ι ℝ E)

theorem regularAt_iff_components :
    RegularAt a f x ↔ ∀ i, RegularAt a (fun y => b.repr (f y) i) x := by
  constructor
  · exact fun h i => h.comp (b.coord i).toContinuousLinearMap.contDiff.contDiffAt
  intro h
  let G := fun i y => b.repr (f y) i • b i
  have hs (i) : RegularAt a (G i) x :=
    (h i).comp (ContinuousLinearMap.toSpanSingleton ℝ (b i)).contDiff.contDiffAt
  have hu (K : Finset ι) : RegularAt a (∑ i ∈ K, G i) x := by
    classical
    induction K using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact of_contDiffAt _ contDiffAt_const
    | @insert i K hi ih =>
      rw [Finset.sum_insert hi]
      exact (hs i).add ih
  refine (hu Finset.univ).congr (Eventually.of_forall fun y => ?_)
  rw [Finset.sum_apply]
  exact (b.sum_repr _).symm

theorem mixedAt_iff_components :
    MixedAt s t f x ↔ ∀ i, MixedAt s t (fun y => b.repr (f y) i) x := by
  constructor
  · exact fun h i => h.comp (b.coord i).toContinuousLinearMap.contDiff.contDiffAt
  intro h
  let G := fun i y => b.repr (f y) i • b i
  have hs (i) : MixedAt s t (G i) x :=
    (h i).comp (ContinuousLinearMap.toSpanSingleton ℝ (b i)).contDiff.contDiffAt
  have hu (K : Finset ι) : MixedAt s t (∑ i ∈ K, G i) x := by
    classical
    induction K using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact mixed_zero _ _ _
    | @insert i K hi ih =>
      rw [Finset.sum_insert hi]
      exact (hs i).add ih
  refine (hu Finset.univ).congr (Eventually.of_forall fun y => ?_)
  rw [Finset.sum_apply]
  exact (b.sum_repr _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {H : P → M} {g₀ : BilinearField 𝓘(ℝ,E) M} {V : Field E H}
    {χ : OpenPartialHomeomorph M E}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

theorem components (hg : SmoothMetric I g₀) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hH : ContMDiffAt J I 1 H x)
    (hV : RegularAt a (coords χ V) x) (k : ι) :
    b.repr (coords χ (D hg a V) x) k =
      part a (fun y => b.repr (coords χ V y) k) x +
      ∑ i, ∑ j, b.repr (christoffel (coefficients χ g₀) (χ (H x)) (b i) (b j)) k *
        part a (fun y => b.repr (χ (H y)) i) x * b.repr (coords χ V x) j := by
  have h₁ (i) : part a (fun y => b.repr (χ (H y)) i) x = b.repr (part a (χ ∘ H) x) i :=
    (part_linear (of_contDiffAt a (chart_c1 hχ hx hH)) (b.coord i).toContinuousLinearMap).eq_of_nhds
  have h₂ : part a (fun y => b.repr (coords χ V y) k) x = b.repr (part a (coords χ V) x) k :=
    (part_linear hV (b.coord k).toContinuousLinearMap).eq_of_nhds
  rw [coords_D_at hg hχ hx hH hV,coordinateD,h₂,map_add,Finsupp.add_apply]
  congr 1
  simp_rw [h₁]
  change b.coord k (christoffel (coefficients χ g₀) (χ (H x)) (part a (χ ∘ H) x)
    (coords χ V x)) = _
  conv_lhs => rw [← b.sum_repr (part a (χ ∘ H) x), ← b.sum_repr (coords χ V x)]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,Basis.coord_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Curvature.AlongMap
