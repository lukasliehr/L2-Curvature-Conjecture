import Curvature.Elliptic.Conventions
import Curvature.Elliptic.LocalBackground
import Curvature.Weighted.Elliptic.Smooth.Coordinate

/-!
# Scalar equations in the reference chart

Definition `st:fd038-1:chart`. The real tests, Borel volume and
ordered Hessians are those of the elliptic conventions. Use the same
density and divergence coefficient as the geometric weak equation.
The full-space weak equations below require only local integrability.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Sobolev (axis classicalGradient)
open DifferenceQuotient (applyField WeakDivergence)
open RicciCoordinates (part flux)

structure Metric (g : Field Mat) : Prop where
  smooth : ContDiff ℝ ∞ g
  symmetric : ∀ x, (g x).IsSymm
  bounds : ∀ x (v : Point),
    (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ 2 * ‖v‖^2

abbrev ρ := RicciCoordinates.density
abbrev q := Weighted.Geometric.densityInverse

def b (g : Field Mat) (x : Point) : Point :=
  WithLp.toLp 2 fun j => (ρ g x)⁻¹ * ∑ i, part i (flux g i j) x

theorem q_entry (g : Field Mat) (x : Point) (i j : Index) :
    q g x i j = ρ g x * (g x)⁻¹ i j := rfl

theorem b_entry (g : Field Mat) (x : Point) (j : Index) :
    b g x j = (ρ g x)⁻¹ * ∑ i, fderiv ℝ (fun y => q g y i j) x (axis i) := rfl

/-- Weak Δ_g u = f. The chosen gradient is unique up to a.e. equality. -/
def Weak (g : Field Mat) (u f : Field ℝ) : Prop :=
  LocallyIntegrable f volume ∧ ∃ D : Field Point,
    WeakGradient ⊤ u D ∧ WeakDivergence ⊤ (applyField (q g) D) (ρ g * f)

/-- Weak ρ f = div W + ρ G with the unweighted Euclidean divergence. -/
structure Source (g : Field Mat) (f : Field ℝ) (W : Field Point) (G : Field ℝ) : Prop where
  left : LocallyIntegrable f volume
  vector : LocallyIntegrable W volume
  right : LocallyIntegrable G volume
  equation : WeakDivergence ⊤ W (ρ g * (f-G))

/-- The nondivergence expression on the actual first and second derivatives. -/
def expression (g : Field Mat) (D : Field Point) (H : Field (Hessian ℝ)) (x : Point) :=
  (∑ i, ∑ j, (g x)⁻¹ i j * H x i j) + ∑ j, b g x j * D x j

def classical (g : Field Mat) (u : Field ℝ) :=
  expression g (classicalGradient u) (classicalGradient (classicalGradient u))

variable {g : Field Mat} {u f G : Field ℝ} {D W : Field Point} {H : Field (Hessian ℝ)}

theorem weak_tests_iff (hu : WeakGradient ⊤ u D) (hf : LocallyIntegrable f volume) :
    Weak g u f ↔ ∀ φ : Test ⊤,
      (∫ x, ⟪euclideanOperator (q g x) (D x),classicalGradient φ x⟫) =
        -(∫ x, ρ g x * f x * φ x) := by
  constructor
  · rintro ⟨_,D',hD',he⟩ φ
    have hh := he φ
    rw [TopologicalSpace.Opens.coe_top,setIntegral_univ,setIntegral_univ] at hh
    refine (integral_congr_ae ?_).trans hh
    have hd : D =ᵐ[volume] D' := by simpa using hu.unique hD'
    filter_upwards [hd] with x hx
    rw [hx]
    rfl
  intro he
  refine ⟨hf,D,hu,fun φ => ?_⟩
  rw [TopologicalSpace.Opens.coe_top,setIntegral_univ,setIntegral_univ]
  exact he φ

theorem source_tests_iff (hf : LocallyIntegrable f volume) (hW : LocallyIntegrable W volume)
    (hG : LocallyIntegrable G volume) :
    Source g f W G ↔ ∀ φ : Test ⊤, (∫ x, ρ g x * (f x-G x) * φ x) =
      -(∫ x, ⟪W x,classicalGradient φ x⟫) := by
  constructor
  · intro h φ
    have he := h.equation φ
    rw [TopologicalSpace.Opens.coe_top,setIntegral_univ,setIntegral_univ] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  intro h
  refine ⟨hf,hW,hG,fun φ => ?_⟩
  rw [TopologicalSpace.Opens.coe_top,setIntegral_univ,setIntegral_univ]
  exact neg_eq_iff_eq_neg.mp (h φ).symm

theorem expression_congr {D' : Field Point} {H' : Field (Hessian ℝ)}
    (hu : WeakGradient ⊤ u D) (hu' : WeakGradient ⊤ u D')
    (hh : WeakHessian ⊤ u H) (hh' : WeakHessian ⊤ u H') :
    expression g D H =ᵐ[volume] expression g D' H' := by
  have hd : D =ᵐ[volume] D' := by simpa using hu.unique hu'
  have he (i j : Index) : (fun x => H x i j) =ᵐ[volume] fun x => H' x i j := by
    simpa using (hh i j).unique (hh' i j)
  filter_upwards [hd,ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx h'
  simp only [expression,hx,h']

namespace Metric

variable (hg : Metric g)
include hg

theorem positive (x : Point) : (g x).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hg.symmetric x))
  intro v hv
  let w : Point := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  rw [star_trivial]
  exact (mul_pos (by norm_num : (0:ℝ) < 1/2)
    (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le (hg.bounds x w).1

theorem geometric : Weighted.Geometric.Metric ⊤ g :=
  ⟨hg.smooth.contDiffOn,fun x _ => hg.positive x⟩

theorem inverse_smooth : ContDiff ℝ ∞ (fun x => (g x)⁻¹) :=
  contDiffOn_univ.mp (Weighted.matrix_inverse isOpen_univ (by simp) hg.smooth.contDiffOn
    (fun x _ => (hg.positive x).det_pos.ne')).1

theorem density_pos (x : Point) : 0 < ρ g x := Real.sqrt_pos.mpr (hg.positive x).det_pos

theorem density_smooth : ContDiff ℝ ∞ (ρ g) := contDiffOn_univ.mp hg.geometric.density_smooth

theorem q_smooth : ContDiff ℝ ∞ (q g) := contDiffOn_univ.mp hg.geometric.densityInverse_smooth

theorem q_symmetric (x : Point) : (q g x).IsSymm := (hg.symmetric x).inv.smul _

theorem flux_smooth (i j : Index) : ContDiff ℝ ∞ (flux g i j) :=
  contDiffOn_univ.mp (hg.geometric.flux_smooth i j)

theorem b_smooth : ContDiff ℝ ∞ (b g) := by
  refine (contDiff_piLp 2).mpr fun j => ?_
  exact (hg.density_smooth.inv fun x => (hg.density_pos x).ne').mul
    (ContDiff.sum fun i _ => DifferenceQuotient.coord_smooth (hg.flux_smooth i j) i)

theorem expression_local (hu : WeakGradient ⊤ u D) (hh : WeakHessian ⊤ u H) :
    LocallyIntegrable (expression g D H) volume := by
  apply LocallyIntegrable.add
  · refine locallyIntegrable_finsetSum _ fun i _ => locallyIntegrable_finsetSum _ fun j _ => ?_
    have hc : Continuous (fun x => (g x)⁻¹ i j) :=
      (RicciCoordinates.coord i j).continuous.comp hg.inverse_smooth.continuous
    exact locallyIntegrableOn_univ.mp (Sobolev.locallyIntegrableOn_smul (Ω := ⊤)
      (hh i j).target hc.continuousOn)
  refine locallyIntegrable_finsetSum _ fun j _ => ?_
  have hc := ((contDiff_piLp 2).mp hg.b_smooth j).continuous
  exact locallyIntegrableOn_univ.mp (Sobolev.locallyIntegrableOn_smul (Ω := ⊤)
    (hu.2 j).target hc.continuousOn)

end Metric
end Curvature.Elliptic.ScalarChart
