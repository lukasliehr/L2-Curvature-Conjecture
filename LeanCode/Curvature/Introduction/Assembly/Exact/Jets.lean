import Curvature.Calculus.IntrinsicPolynomials
import Curvature.Introduction.Development.EndCurvature.Coordinates
import Curvature.Sequence.InitialHierarchy

/-!
# The intrinsic jets in an arbitrary chart

For `st:ff001-1:exact`, the components of the covariant jets of the
Ricci tensor and of a symmetric form are the iterated coordinate
derivatives in every chart of the maximal atlas. Each covariant
derivative is computed from the germ of the preceding components.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Introduction.Assembly.Exact
open Harmonic (X metricMatrix field_metricMatrix metricMatrix_ricci)
open Initial (basis)
open Tensor (Field RegularOn inChart covariantDerivative smooth_covariantDerivative)
open Chart (covJet covTwo christoffel)
open Calculus.IntrinsicPolynomials (ricciJet secondJet)
open Calculus.ProductDerivative (Index)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {g k : BilinearField I M} (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M)

theorem basis_comp {n : ℕ} (a : Fin n → Index) : basis ∘ a = RicciCoordinates.axis ∘ a :=
  funext fun i => RicciCoordinates.basis_apply (a i)

include hχ in
/-- A recursively differentiated tensor has the recursively
differentiated components. -/
theorem jet_components {q : ℕ} {F : ∀ j, Field X M 0 (q+j)}
    (hF : ∀ j, RegularOn basis ∞ (F j) univ)
    (hs : ∀ j, F (j+1) = covariantDerivative basis hg.toSmoothMetric (F j))
    {A : X → X [×q]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A χ.target)
    (h₀ : ∀ i a, ∀ x ∈ χ.target, inChart basis χ (F 0) i a x = A x (basis ∘ a))
    (j : ℕ) (i : Fin 0 → Index) (a : Fin (q+j) → Index) {x : X} (hx : x ∈ χ.target) :
    inChart basis χ (F j) i a x =
      covJet (christoffel (Atlas.coefficients χ g)) A j x (basis ∘ a) := by
  induction j generalizing i x with
  | zero => exact h₀ i a x hx
  | succ j ih =>
    have hd := Chart.contDiffOn_covJet χ.open_target (hg.chart_metric hχ).smooth_christoffel hA j
    rw [hs j]
    have he : inChart basis χ (covariantDerivative basis hg.toSmoothMetric (F j)) i a x =
        Tensor.covarAt basis g χ (F j) x (basis (a 0)) i (Fin.tail a) := by
      obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
      exact Tensor.covariantDerivative_inChart hg.toSmoothMetric hχ hp isOpen_univ
        (mem_univ _) (hF j) _ _
    rw [he]
    exact (covDeriv_components basis χ
      ((hd.contDiffAt (χ.open_target.mem_nhds hx)).differentiableAt (by simp)) i a
      (fun l => eventuallyEq_of_mem (χ.open_target.mem_nhds hx) fun _ hy => ih i l hy)).symm

include hχ in
theorem ricci_components (j : ℕ) (i : Fin 0 → Index) (a : Fin (2+j) → Index) {x : X}
    (hx : x ∈ χ.target) :
    inChart basis χ (hg.ricciJetTensor j) i a x =
      ricciJet j a (metricMatrix χ g) (metricMatrix χ k) x := by
  have h := jet_components hg hχ (F := hg.ricciJetTensor)
    (Sequence.InitialHierarchy.ricci_regular hg) (hg.ricciJetTensor_succ basis)
    (A := covTwo (E := X) ∘ Chart.ricci (Atlas.coefficients χ g))
    ((covTwo (E := X)).contDiff.comp_contDiffOn (hg.chart_metric hχ).smooth_ricci)
    (fun i a x hx => ?_) j i a hx
  · rw [h,basis_comp,ricciJet,field_metricMatrix]
  · obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
    letI := tangent_finite I p
    rw [Tensor.inChart_apply basis hχ hp,Tensor.components_eq_evaluate,← Tensor.covariant_apply,
      SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
    change hg.ricciValue p (Atlas.coordinateBasis hχ hp basis (a 0))
      (Atlas.coordinateBasis hχ hp basis (a 1)) = _
    rw [Harmonic.ricci_inChart hg hχ hp]
    simp only [Atlas.coordinateBasis_apply,ContinuousLinearEquiv.apply_symm_apply]
    rfl

include hχ in
theorem second_components (hk : RegularOn basis ∞ (Tensor.ofFormField k) univ)
    (j : ℕ) (i : Fin 0 → Index) (a : Fin (2+(j+1)) → Index) {x : X} (hx : x ∈ χ.target) :
    inChart basis χ (hg.covJets hk.coarea (j+1)) i a x =
      secondJet j a (metricMatrix χ g) (metricMatrix χ k) x := by
  have hd := Development.EndCurvature.chart_data hg hχ hk
  have h := jet_components hg hχ (F := hg.covJets hk.coarea)
    (Sequence.InitialHierarchy.form_regular hg hk) (hg.covJets_succ hk.coarea)
    (A := covTwo (E := X) ∘ RicciCoordinates.field (metricMatrix χ k))
    ((covTwo (E := X)).contDiff.comp_contDiffOn (RicciCoordinates.field_regular hd.second))
    (fun i a x hx => ?_) (j+1) i a hx
  · rw [h,basis_comp,secondJet,field_metricMatrix χ g]
  · rw [Subsingleton.elim i Fin.elim0,field_metricMatrix]
    exact (Development.EndCurvature.second_entry hχ k hx a).trans (by
      rw [basis_comp]
      rfl)

end Curvature.Introduction.Assembly.Exact
