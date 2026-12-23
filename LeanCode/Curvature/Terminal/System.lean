import Curvature.Terminal.System.Constraints
import Curvature.Terminal.System.Monomials

/-!
# The elliptic system in harmonic coordinates

Lemma `st:terminal-all:system`. The hypersurface equations are read in
the coordinate basis. The gauge functions of the harmonic chart vanish
on its open image, so the Ricci formula keeps only the principal part
and the quadratic array. The covariant derivative of the second form is
expanded with the Christoffel symbols of the chart metric.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Harmonic (X metricMatrix)
open DivCurl (TimeOrientation MaximalVacuum)
open Atlas (coordinateBasis)
open RicciCoordinates (Γ Q part grad gauge)
open Calculus.ProductDerivative (Term total)
local notation "I" => 𝓘(ℝ,X)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph M X)

local notation "G₀" => metric (g := g) (j := j) χ
local notation "K₀" => second h χ

/-- The three equations at a point of the chart. The metric matrix is
`g`, its inverse carries the contractions, `Q` is the quadratic array of
the Ricci formula and `Γ` are the Christoffel symbols of `g`. -/
structure System (x : X) : Prop where
  electric (a b : Spatial) :
    ∑ i, ∑ l, (G₀ x)⁻¹ i l * part i (part l fun y => difference G₀ y (a,b)) x =
      -2 * curvature h χ x ![a.succ,0,b.succ,0] -
        2 * (∑ c, ∑ d, K₀ x a c * (G₀ x)⁻¹ c d * K₀ x d b) +
        2 * Q (G₀ x)⁻¹ (grad G₀ x) a b
  codazzi (a b c : Spatial) :
    part a (fun y => matrix K₀ y (b,c)) x - part b (fun y => matrix K₀ y (a,c)) x =
      -curvature h χ x ![c.succ,0,a.succ,b.succ] +
        (∑ l, Γ G₀ l a c x * K₀ x b l) - ∑ l, Γ G₀ l b c x * K₀ x a l
  divergence (c : Spatial) :
    ∑ a, ∑ b, (G₀ x)⁻¹ a b * part a (fun y => matrix K₀ y (b,c)) x =
      ∑ a, ∑ b, (G₀ x)⁻¹ a b *
        ((∑ l, Γ G₀ l a b x * K₀ x l c) + ∑ l, Γ G₀ l a c x * K₀ x b l)

namespace System

variable {h χ} (hc : χ ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ χ.source)

include hc hp

local notation "D₀" => coordinateBasis hc hp Initial.basis

omit [IsManifold J ∞ N] in
theorem inverse_gram {γ : BilinearField I M} (hγ : IsRiemannian I γ) :
    Initial.inverseGram hγ D₀ = (metricMatrix χ γ (χ p))⁻¹ := by
  rw [Initial.inverseGram,← Harmonic.gram_metricMatrix]
  apply congrArg Inv.inv
  ext i l
  rw [Matrix.of_apply,Chart.gram_apply,Atlas.coefficients_apply hc hp]
  rfl

omit [IsManifold I ∞ M] in
theorem second_entry (a b : Spatial) :
    K₀ (χ p) a b = h.k p (D₀ a)
      (D₀ b) := by
  rw [second,metricMatrix,Matrix.of_apply,Atlas.coefficients_apply hc hp,
    Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply]
  simp [Initial.basis,Sobolev.axis]

theorem second_symm : (K₀ (χ p)).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    rw [second_entry hc hp,second_entry hc hp,h.second_symmetric]

theorem ricci_entry (a b : Spatial) :
    h.spatial.ricciValue p (D₀ a)
        (D₀ b) =
      RicciCoordinates.ricci G₀ (χ p) a b := by
  rw [Harmonic.ricci_inChart h.spatial hc hp,metric,
    Harmonic.metricMatrix_ricci h.spatial hc (χ.map_source hp),
    Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp [Initial.basis,Sobolev.axis]

/-- The coordinate components of the covariant derivative of `k`. -/
theorem derivative_entry (a b l : Spatial) :
    Tensor.components (D₀) 0 3
        (Harmonic.Buffered.nabla h.spatial h.k p) (Fin.elim0,![a,b,l]) =
      part a (fun y => matrix K₀ y (b,l)) (χ p) -
        ((∑ m, Γ G₀ m a b (χ p) * K₀ (χ p) m l) +
          ∑ m, Γ G₀ m a l (χ p) * K₀ (χ p) b m) := by
  have hk := (Tensor.regularOn_ofFormField_iff _).mp (h.k_smooth Initial.basis)
  have hy := χ.map_source hp
  have hn := Harmonic.Buffered.nabla_coord hc hk h.spatial hy a b l
  have hd : DifferentiableAt ℝ K₀ (χ p) :=
    ((chart_data h χ hc).second.contDiffAt (χ.open_target.mem_nhds hy)).differentiableAt
      (by simp)
  rw [← Tensor.inChart_apply Initial.basis hc hp]
  refine Eq.trans hn (congrArg (· - _) ?_)
  exact (RicciCoordinates.part_coord hd a b l).symm

theorem curvature_electric (a b : Spatial) :
    curvature h χ (χ p) ![a.succ,0,b.succ,0] =
      h.ambient.four (j p) (mfderiv I J j p (D₀ a)) (T p)
        (mfderiv I J j p (D₀ b)) (T p) := by
  rw [curvature_apply h χ hc hp]
  refine congrArg (h.ambient.jet 0 (j p)) (funext fun k => ?_)
  fin_cases k <;> rfl

theorem curvature_codazzi (a b l : Spatial) :
    curvature h χ (χ p) ![l.succ,0,a.succ,b.succ] =
      h.ambient.four (j p) (mfderiv I J j p (D₀ a))
        (mfderiv I J j p (D₀ b))
        (mfderiv I J j p (D₀ l)) (T p) := by
  rw [curvature_apply h χ hc hp,h.ambient.pair_symmetry]
  refine congrArg (h.ambient.jet 0 (j p)) (funext fun k => ?_)
  fin_cases k <;> rfl

/-- The equations at every point of a harmonic chart. -/
theorem of_chart (hh : Harmonic.HarmonicCoordinates h.spatial χ) : System h χ (χ p) := by
  have hy := χ.map_source hp
  have hn := χ.open_target.mem_nhds hy
  have hA : RicciCoordinates.Metric₂ G₀ χ.target :=
    Harmonic.metricMatrix_two h.spatial hc
  have hk := second_symm (h := h) hc hp
  refine ⟨fun a b => ?_,fun a b c => ?_,fun c => ?_⟩
  · have hz (q : Spatial) : gauge G₀ q =ᶠ[𝓝 (χ p)] fun _ => 0 := by
      filter_upwards [hn] with y hy
      obtain ⟨q',hq,rfl⟩ := χ.surjOn hy
      exact Harmonic.gauge_zero h.spatial hc hq hh q
    have hzero (i q : Spatial) : part i (gauge G₀ q) (χ p) = 0 := by
      rw [part,(hz q).fderiv_eq,fderiv_const_apply,zero_apply]
    have hR := hA.ricci_formula hy a b
    rw [hzero,hzero,add_zero,mul_zero,add_zero] at hR
    have hE := electric_basis h D₀ (D₀ a) (D₀ b)
    rw [← curvature_electric (h := h) hc hp,ricci_entry (h := h) hc hp,hR,inverse_gram hc hp] at hE
    simp only [← second_entry (h := h) hc hp] at hE
    have hp₂ (i l : Spatial) :
        part i (part l fun y => difference G₀ y (a,b)) (χ p) =
          RicciCoordinates.hess G₀ (χ p) i l a b := by
      have he : part l (fun y => difference G₀ y (a,b)) =ᶠ[𝓝 (χ p)] fun y => part l G₀ y a b := by
        filter_upwards [hn] with y hy
        have hs : (fun y => difference G₀ y (a,b)) = fun y => G₀ y a b - (1 : Block) a b := rfl
        rw [hs,part,fderiv_sub_const]
        exact RicciCoordinates.part_coord (hA.diff hy) l a b
      rw [part,he.fderiv_eq]
      exact RicciCoordinates.part_coord (hA.part_diff hy l) i a b
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      congrArg (_ * ·) (hp₂ i l)]
    linear_combination 2 * hE
  · have hC := codazzi_basis h D₀ a b c
    rw [derivative_entry hc hp,derivative_entry hc hp,← curvature_codazzi (h := h) hc hp] at hC
    have hs (m : Spatial) : Γ G₀ m a b (χ p) = Γ G₀ m b a (χ p) :=
      RicciCoordinates.G_symm (hA.grad_symm hy) _ _ _ _
    simp only [hs] at hC
    linear_combination hC
  · have hV := divergence_basis h D₀ c
    have hs (a b : Spatial) :
        Tensor.components D₀ 0 3 (Harmonic.Buffered.nabla h.spatial h.k p) (Fin.elim0,![b,c,a]) =
          Tensor.components D₀ 0 3 (Harmonic.Buffered.nabla h.spatial h.k p)
            (Fin.elim0,![b,a,c]) := by
      rw [derivative_entry hc hp,derivative_entry hc hp]
      have he : (fun y => matrix K₀ y (c,a)) =ᶠ[𝓝 (χ p)]
          fun y => matrix K₀ y (a,c) := by
        filter_upwards [hn] with y hy
        obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
        exact (second_symm hc hq).apply a c
      rw [part,he.fderiv_eq,add_comm]
      simp only [hk.apply _ a,hk.apply _ c]
      rfl
    have hi (a b : Spatial) : (G₀ (χ p))⁻¹ a b = (G₀ (χ p))⁻¹ b a :=
      (hA.symm _ hy).inv.apply b a
    rw [inverse_gram hc hp,Finset.sum_comm] at hV
    simp only [hs,derivative_entry hc hp] at hV
    change ∑ a, ∑ b, (G₀ (χ p))⁻¹ b a * _ = 0 at hV
    simp only [fun a b => hi b a,mul_sub,Finset.sum_sub_distrib] at hV
    exact sub_eq_zero.mp hV

end System

variable {h χ} [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {m : ℕ} {η : ℝ}

omit [T2Space M] in
/-- The elliptic system on the ball of radius three, and the form of its
nonlinear terms. The lists of products do not depend on the datum. -/
theorem system :
    (∀ _ : Setting h χ m η, ∀ x ∈ ball (0:X) 3, System h χ x) ∧
    (∀ a b : Spatial, ∃ l : List Term, System.MetricProducts 2 l ∧
      ∀ A B x, total l A B x = Q (A x)⁻¹ (grad A x) a b) ∧
    ∀ i a b : Spatial, ∃ l : List Term, System.MetricProducts 1 l ∧
      ∀ A B x, total l A B x = Γ A i a b x := by
  refine ⟨fun S x hx => ?_,System.quadratic_products,System.symbol_products⟩
  obtain ⟨p,hp,rfl⟩ := χ.surjOn (S.target (ball_subset_closedBall hx))
  exact System.of_chart S.chart hp S.harmonic

end Curvature.Terminal
