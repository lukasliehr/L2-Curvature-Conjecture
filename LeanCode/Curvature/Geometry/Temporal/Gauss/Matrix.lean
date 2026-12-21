import Curvature.Geometry.Temporal.Gauss.Contractions
import Curvature.Geometry.Temporal.Notation
import Curvature.Harmonic.Laplacian

/-!
# The quadratic second form in label coordinates

For `st:fd010-1:normal-consequences`, symmetry of the second form follows
from the adapted slice at the given time. Thus the raised slot gives
the stated matrix product even at an attained endpoint.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Sobolev (axis)
open Chart Atlas

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)
    {z : Model} {χ : OpenPartialHomeomorph N X}

theorem gauss_K_symm (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    (P.K h χ z).IsSymm := by
  let a := inLabels F χ z
  have hr : z ∈ region I J F χ a := ⟨hz,mem_extChartAt_source a⟩
  obtain ⟨V,hV⟩ := h.slab.metric.representative_spec a
  obtain ⟨U,hU,d⟩ := P.gauss_data h hχ hr hV
  obtain ⟨W,hw,Q⟩ := d.pullback hU
  have he (i j) : P.K h χ z i j = (d.slice Q).b z.2 (axis i) (axis j) :=
    (P.label_second h hχ hr hV (axis i) (axis j)).trans (d.second Q hU hw _ _).symm
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [he,he,(d.slice Q).b_symm (x := z.2) ⟨hU,hw⟩]

theorem square_matrix (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)
    (i j : Fin 3) :
    let k := coefficients χ (P.second h z.1) z.2
    k (axis i) ((coefficients χ (P.metric z.1) z.2).inverse (k (axis j))) =
      (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j := by
  intro k
  let b := Initial.basis
  have hbasis (r : Fin 3) : b r = axis r := by simp [b,Initial.basis,axis]
  let H := coefficients χ (P.metric z.1) z.2
  let w := H.inverse (k (axis j))
  have hg := (P.riemannian h ⟨z.1,hz.1⟩).chart_metric hχ
  have hs := P.gauss_K_symm h hχ hz
  have hb (a) : b.repr w a = ∑ r, (P.G χ z)⁻¹ a r * P.K h χ z r j := by
    rw [hg.coord_inverse_gram hz.2 b w a]
    change (∑ r, (gram H b)⁻¹ a r * H (H.inverse (k (axis j))) (b r)) = _
    have hi : H.IsInvertible := hg.invertible _ hz.2
    rw [hi.self_apply_inverse]
    have he : gram H b = P.G χ z := Harmonic.gram_metricMatrix _ _ _
    rw [he]
    simp only [hbasis]
    exact Finset.sum_congr rfl fun r _ => congrArg ((P.G χ z)⁻¹ a r * ·) (hs.apply r j)
  change k (axis i) w = _
  rw [Matrix.mul_assoc,Matrix.mul_apply,← b.sum_repr w,map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul,smul_eq_mul,hb,Matrix.mul_apply,mul_comm,hbasis]
    rfl

end Curvature.Temporal.Parametrization
