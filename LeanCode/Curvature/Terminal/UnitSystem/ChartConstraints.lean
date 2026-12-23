import Curvature.Terminal.Cap.Constraints

/-!
# The constraint equations of a slice in a chart

For `st:terminal-all:extension`. Suppose that a metric and a smooth
symmetric form on a three-manifold satisfy the maximal vacuum
constraints. Then their Cartesian expressions satisfy them on the target
of every chart in the maximal atlas. Completeness, connectedness and
separation of the manifold are not used. The divergence contracts the
derivative with the first form slot.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X metricMatrix smooth_metricMatrix coordinate_metric)
open Extension.Classical (Matrix3 Spatial metricTrace divergence normKsq scalarCurvature
  christoffel)
open Extension.Radial (partial₁)
open Atlas (coordinateBasis)
open Terminal.Cap (gamma_local)
open RicciCoordinates (Γ part)

local notation "I" => 𝓘(ℝ,X)

private theorem scalar_patch {U : Set X} {G K : X → Matrix3}
    (h : Einstein.ConstraintFields.Patch U G K) {x : X} (hx : x ∈ U) :
    Einstein.ConstraintFields.scalar G x = scalarCurvature partial₁ G x := by
  have he := gamma_local h.openSet h.smooth_metric
  have hd (a i j : Spatial) := ((he a i j).eventuallyEq_of_mem
    (h.openSet.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hc (a i j : Spatial) := he a i j hx
  rw [Einstein.ConstraintFields.scalar,Einstein.ConstraintFields.trace,
    scalarCurvature,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (G x)⁻¹ j l = (G x)⁻¹ l j :=
    (Matrix.isHermitian_iff_isSymm.mp (h.positive _ hx).isHermitian).inv.apply l j
  simp only [hi,RicciCoordinates.ricci,Matrix.of_apply,Finset.sum_sub_distrib,
    partial₁,Extension.Radial.basisVector,part,RicciCoordinates.axis,hd,hc]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

theorem coordinate_symmetric {k : BilinearField I M} (hs : ∀ p : M, ∀ u v, k p u v = k p v u)
    (χ : OpenPartialHomeomorph M X) (x : X) : (metricMatrix χ k x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => hs _ _ _

variable [IsManifold I ∞ M] {g k : BilinearField I M} (hg : IsRiemannian I g)
    (hk : Atlas.SmoothEntries Initial.basis k) (hs : ∀ p : M, ∀ u v, k p u v = k p v u)
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)

include hg hk hs hχ in
theorem coordinate_patch :
    Einstein.ConstraintFields.Patch χ.target (metricMatrix χ g) (metricMatrix χ k) :=
  ⟨χ.open_target,fun i j => RicciCoordinates.coord_regular (smooth_metricMatrix hg hχ) i j,
    fun i j => RicciCoordinates.coord_regular (Harmonic.Buffered.smooth_k hχ hk) i j,
    (coordinate_metric hg hχ).pos,fun x _ => coordinate_symmetric hs χ x⟩

variable {p : M} (hp : p ∈ χ.source)

omit [IsManifold I ∞ M] in
theorem coordinate_entry (k : BilinearField I M) (i j : Spatial) :
    metricMatrix χ k (χ p) i j =
      k p (coordinateBasis hχ hp Initial.basis i) (coordinateBasis hχ hp Initial.basis j) := by
  rw [metricMatrix,Matrix.of_apply,Atlas.coefficients_apply hχ hp,
    Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply]
  simp [Initial.basis,Sobolev.axis]

theorem coordinate_gram : Initial.inverseGram hg (coordinateBasis hχ hp Initial.basis) =
    (metricMatrix χ g (χ p))⁻¹ := by
  rw [Initial.inverseGram,← Harmonic.gram_metricMatrix]
  apply congrArg Inv.inv
  ext i j
  rw [Matrix.of_apply,Chart.gram_apply,Atlas.coefficients_apply hχ hp]
  rfl

include hχ hp

theorem coordinate_trace (k : BilinearField I M) :
    metricTrace (metricMatrix χ g) (metricMatrix χ k) (χ p) = Initial.trace hg k p := by
  rw [Initial.trace_components _ _ (coordinateBasis hχ hp Initial.basis),
    coordinate_gram hg hχ hp]
  simp only [metricTrace,coordinate_entry hχ hp]

theorem coordinate_length (k : BilinearField I M) :
    normKsq (metricMatrix χ g) (metricMatrix χ k) (χ p) = Initial.normSq hg k p := by
  rw [Initial.normSq_components _ _ (coordinateBasis hχ hp Initial.basis),
    coordinate_gram hg hχ hp]
  simp only [normKsq,coordinate_entry hχ hp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hk hs

theorem coordinate_scalar : scalarCurvature partial₁ (metricMatrix χ g) (χ p) = hg.scalar p := by
  have h := coordinate_patch hg hk hs hχ
  rw [← scalar_patch h (χ.map_source hp),h.scalar_eq (χ.map_source hp),
    Harmonic.field_metricMatrix]
  exact (Hypersurface.traces_inChart hg.toSmoothMetric hχ hp).2.symm

theorem coordinate_derivative (i j l : Spatial) :
    Tensor.components (coordinateBasis hχ hp Initial.basis) 0 3
      (Harmonic.Buffered.nabla hg k p) (Fin.elim0,![i,j,l]) =
      partial₁ i (fun x => metricMatrix χ k x l j) (χ p) -
        ∑ a, (christoffel partial₁ (metricMatrix χ g) a i l (χ p) *
          metricMatrix χ k (χ p) a j +
          christoffel partial₁ (metricMatrix χ g) a i j (χ p) *
          metricMatrix χ k (χ p) l a) := by
  let G := metricMatrix χ g
  let K := metricMatrix χ k
  have hy := χ.map_source hp
  have h := Harmonic.Buffered.nabla_coord hχ hk hg hy i j l
  have hc : Tensor.inChart Initial.basis χ (Harmonic.Buffered.nabla hg k)
      Fin.elim0 ![i,j,l] (χ p) = Extension.Ball.Density.D₁ K (χ p) i j l -
        ((∑ a, RicciCoordinates.Γ G a i j (χ p) * K (χ p) a l) +
         ∑ a, RicciCoordinates.Γ G a i l (χ p) * K (χ p) j a) := h
  rw [Tensor.inChart_apply Initial.basis hχ hp] at hc
  have hs' (x) : (K x).IsSymm := coordinate_symmetric hs χ x
  have hd : Extension.Ball.Density.D₁ K (χ p) i j l =
      partial₁ i (fun x => K x l j) (χ p) := by
    have hh := ((coordinate_patch hg hk hs hχ).smooth_second.contDiffAt
      (χ.open_target.mem_nhds hy)).differentiableAt (by simp)
    rw [show (fun x => K x l j) = fun x => K x j l from funext fun x => (hs' x).apply j l]
    exact (RicciCoordinates.part_coord hh i j l).symm
  have hg' (b u v) := gamma_local χ.open_target (smooth_metricMatrix hg hχ) b u v hy
  rw [hc,hd,← Finset.sum_add_distrib]
  apply congrArg (_ - ·)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg',hg',add_comm,(hs' _).apply a j,(hs' _).apply l a]

theorem coordinate_divergence (j : Spatial) :
    divergence partial₁ (metricMatrix χ g) (metricMatrix χ k) (χ p) j =
      Initial.divergence hg k p (coordinateBasis hχ hp Initial.basis j) := by
  rw [Initial.divergence_components _ _ (coordinateBasis hχ hp Initial.basis),
    coordinate_gram hg hχ hp,Finset.sum_comm]
  simp only [divergence,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hi : (metricMatrix χ g (χ p))⁻¹ l i = (metricMatrix χ g (χ p))⁻¹ i l :=
    (Matrix.isHermitian_iff_isSymm.mp
      ((coordinate_metric hg hχ).pos _ (χ.map_source hp)).inv.isHermitian).apply i l
  rw [hi]
  exact congrArg (_ * ·) (coordinate_derivative hg hk hs hχ hp i j l).symm

omit hp in
/-- The maximal vacuum constraints hold for the Cartesian fields on the
whole target of the chart. -/
theorem coordinate_constraints (hc : Initial.Constraints hg k) {x : X} (hx : x ∈ χ.target) :
    metricTrace (metricMatrix χ g) (metricMatrix χ k) x = 0 ∧
      divergence partial₁ (metricMatrix χ g) (metricMatrix χ k) x = 0 ∧
      scalarCurvature partial₁ (metricMatrix χ g) x =
        normKsq (metricMatrix χ g) (metricMatrix χ k) x := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  obtain ⟨ht,hd,hn⟩ := hc p
  refine ⟨(coordinate_trace hg hχ hp k).trans ht,?_,?_⟩
  · ext j
    rw [coordinate_divergence hg hk hs hχ hp,hd]
    rfl
  · rw [coordinate_scalar hg hk hs hχ hp,coordinate_length hg hχ hp]
    exact hn

end Curvature.Terminal.UnitSystem
