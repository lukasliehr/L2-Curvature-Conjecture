import Curvature.Terminal.Cap.Constraints.Cartesian

/-!
# The divergence in the cap coordinates

Lemma 125.6 (`st:fd188-1:cap-data`). The intrinsic contraction uses
the last covariant slot of the second form. Swap its old slots by
symmetry in both the ordinary derivative and the two connection terms.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Harmonic (X metricMatrix smooth_metricMatrix coordinate_metric)
open Extension.Classical (Matrix3 Spatial metricTrace divergence normKsq scalarCurvature christoffel)
open Extension.Radial (partial₁)
open Atlas (coordinateBasis)

local notation "I" => 𝓘(ℝ,X)

variable (D : MaximalData) {χ : OpenPartialHomeomorph D.M X}
    (hχ : χ ∈ maximalAtlas I ∞ D.M) {p : D.M} (hp : p ∈ χ.source)

include hχ hp

theorem derivative_entry (i j l : Spatial) :
    Tensor.components (coordinateBasis hχ hp Initial.basis) 0 3
      (Harmonic.Buffered.nabla D.metric D.k p) (Fin.elim0,![i,j,l]) =
      partial₁ i (fun x => metricMatrix χ D.k x l j) (χ p) -
        ∑ a, (christoffel partial₁ (metricMatrix χ D.g) a i l (χ p) *
          metricMatrix χ D.k (χ p) a j +
          christoffel partial₁ (metricMatrix χ D.g) a i j (χ p) *
          metricMatrix χ D.k (χ p) l a) := by
  let G := metricMatrix χ D.g
  let K := metricMatrix χ D.k
  have hy := χ.map_source hp
  have h := Harmonic.Buffered.nabla_coord hχ D.regular D.metric hy i j l
  have hc : Tensor.inChart Initial.basis χ (Harmonic.Buffered.nabla D.metric D.k)
      Fin.elim0 ![i,j,l] (χ p) = Extension.Ball.Density.D₁ K (χ p) i j l -
        ((∑ a, RicciCoordinates.Γ G a i j (χ p) * K (χ p) a l) +
         ∑ a, RicciCoordinates.Γ G a i l (χ p) * K (χ p) j a) := h
  rw [Tensor.inChart_apply Initial.basis hχ hp] at hc
  have hs (x) : (K x).IsSymm := symmetric D D.k D.symmetric χ x
  have hd : Extension.Ball.Density.D₁ K (χ p) i j l =
      partial₁ i (fun x => K x l j) (χ p) := by
    have hh := ((chart_patch D hχ).smooth_second.contDiffAt
      (χ.open_target.mem_nhds hy)).differentiableAt (by simp)
    rw [show (fun x => K x l j) = fun x => K x j l from funext fun x => (hs x).apply j l]
    exact (RicciCoordinates.part_coord hh i j l).symm
  have hg (b u v) := gamma_local χ.open_target (smooth_metricMatrix D.metric hχ) b u v hy
  rw [hc,hd,← Finset.sum_add_distrib]
  apply congrArg (_ - ·)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg,hg,add_comm,(hs _).apply a j,(hs _).apply l a]

theorem chart_divergence (j : Spatial) :
    divergence partial₁ (metricMatrix χ D.g) (metricMatrix χ D.k) (χ p) j =
      Initial.divergence D.metric D.k p (coordinateBasis hχ hp Initial.basis j) := by
  rw [Initial.divergence_components _ _ (coordinateBasis hχ hp Initial.basis),
    inverse_gram D hχ hp,Finset.sum_comm]
  simp only [divergence,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hi : (metricMatrix χ D.g (χ p))⁻¹ l i = (metricMatrix χ D.g (χ p))⁻¹ i l :=
    (Matrix.isHermitian_iff_isSymm.mp
      ((coordinate_metric D.metric hχ).pos _ (χ.map_source hp)).inv.isHermitian).apply i l
  rw [hi]
  exact congrArg (_ * ·) (derivative_entry D hχ hp i j l).symm

end Curvature.Terminal.Cap
