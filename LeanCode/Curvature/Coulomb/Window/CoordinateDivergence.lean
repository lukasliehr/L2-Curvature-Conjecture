import Curvature.Coulomb.Window.Cartesian
import Curvature.Elliptic.Conventions
import Curvature.Geometry.InverseMetric
import Curvature.Measure.Divergence.Weight

/-!
# The external divergence in coordinates

Lemma `st:fm043-1:coordinate-divergence`. On a slice `(ℝ³,g)` the equation `div_g F = f` for
tests with values in `V` is the equation `∂ᵢ(qⁱʲ Fⱼ) = ρ f` with real tests and Lebesgue
measure. One direction uses the tests `φ e`, the other an orthonormal expansion of the test.
If `F` has weak derivatives, then `∂ᵢ qⁱᵃ = -qⁱʲ Γᵃᵢⱼ` gives `f = tr_g ∇F`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients)
open CoordinateDensity (matrix density form)
open Sobolev (HasWeakDeriv axis testD testD_cons testD_nil)
open Elliptic (testFlux)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : BilinearField I X}

/-- The coefficients `qⁱʲ = ρ gⁱʲ`. -/
def flux (g : BilinearField I X) (y : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  density g y • (matrix g y)⁻¹

/-- The components of a one-form in the global chart, as a Euclidean array. -/
def components (F : Field X V 1) (y : X) : Elliptic.Form V :=
  WithLp.toLp 2 fun j => entry ξ F (fun _ => j) y

/-- The equation `∂ᵢ(qⁱʲ Fⱼ) = ρ f` in distributions for Lebesgue measure, with real tests. -/
def CoordinateDivergence (g : BilinearField I X) (F : Field X V 1) (f : X → V) : Prop :=
  ∀ φ : Elliptic.Test ⊤, -testFlux (flux g) (components F) φ = ∫ y, φ y • (density g y • f y)

theorem flux_entry (y : X) (i j : Fin 3) :
    flux g y i j = density g y * (matrix g y)⁻¹ i j := rfl

theorem testFlux_top (q : X → Matrix (Fin 3) (Fin 3) ℝ) (D : X → Elliptic.Form V)
    (φ : Elliptic.Test ⊤) : testFlux q D φ =
      ∑ i, ∑ j, ∫ y, fderiv ℝ φ y (axis i) • (q y i j • D y j) := by
  simp only [testFlux,Elliptic.vol_top,testD_cons,testD_nil]

section Integrals

theorem locallyIntegrable_mul {A : X → V} (hA : LocallyIntegrable A) {c : X → ℝ}
    (hc : Continuous c) : LocallyIntegrable fun y => c y • A y := by
  rw [← locallyIntegrableOn_univ] at hA ⊢
  exact hA.continuousOn_smul isClosed_univ.isLocallyClosed hc.continuousOn

theorem integrable_test {A : X → V} (hA : LocallyIntegrable A) (φ : Elliptic.Test ⊤) :
    Integrable fun y => φ y • A y :=
  hA.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport

variable [CompleteSpace V] {A ψ : X → V}

theorem integral_inner_smul (hA : LocallyIntegrable A) {φ : X → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (e : V) :
    Integrable (fun y => ⟪A y,φ y • e⟫) ∧ ∫ y, ⟪A y,φ y • e⟫ = ⟪∫ y, φ y • A y,e⟫ := by
  have hi : Integrable fun y => φ y • A y :=
    hA.integrable_smul_left_of_hasCompactSupport hφ hc
  have he (y : X) : ⟪A y,φ y • e⟫ = ⟪e,φ y • A y⟫ := by
    rw [inner_smul_right,inner_smul_right,real_inner_comm]
  simp only [he]
  exact ⟨hi.const_inner e,(integral_inner hi e).trans (real_inner_comm _ _)⟩

/-- The pairing with a vector test through its orthonormal components. -/
theorem integral_inner_expand {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (hA : LocallyIntegrable A) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y => ⟪A y,ψ y⟫) ∧
      ∫ y, ⟪A y,ψ y⟫ = ∑ k, ⟪∫ y, ⟪b k,ψ y⟫ • A y,b k⟫ := by
  have h (k : ι) := integral_inner_smul hA (φ := fun y => ⟪b k,ψ y⟫) (continuous_const.inner hψ)
    (hc.comp_left (g := fun v => ⟪b k,v⟫) (inner_zero_right _)) (b k)
  have he : (fun y => ⟪A y,ψ y⟫) = fun y => ∑ k, ⟪A y,⟪b k,ψ y⟫ • b k⟫ := by
    funext y
    rw [← inner_sum,b.sum_repr']
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1,?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  exact Finset.sum_congr rfl fun k _ => (h k).2

end Integrals

variable (hg : IsRiemannian I g)
include hg

theorem density_continuous : Continuous (density g) :=
  (CoordinateDensity.density_smooth hg).continuous

theorem flux_smooth (i j : Fin 3) : ContDiff ℝ ∞ fun y => flux g y i j :=
  (CoordinateDensity.density_smooth hg).mul (contDiffOn_univ.mp
    ((CoordinateDensity.metric_on hg).smooth_inverse_entry _ i j))

theorem matrix_inverse_symm (y : X) (i j : Fin 3) :
    (matrix g y)⁻¹ i j = (matrix g y)⁻¹ j i :=
  (CoordinateDensity.metric_on hg).inverse_gram_symm (mem_univ y) _ i j

/-- Local integrability for the metric volume and for Lebesgue measure agree. -/
theorem locallyIntegrable_density {f : X → V} :
    LocallyIntegrable f (volumeMeasure hg) ↔ LocallyIntegrable f := by
  have hm : Measurable fun y => (density g y).toNNReal :=
    (density_continuous hg).measurable.real_toNNReal
  have he : LocallyIntegrable f (volumeMeasure hg) ↔
      LocallyIntegrable fun y => density g y • f y := by
    rw [locallyIntegrable_iff,locallyIntegrable_iff]
    refine forall₂_congr fun K hK => ?_
    rw [IntegrableOn,IntegrableOn,volume_density hg,
      show (fun y => ENNReal.ofReal (density g y)) =
        fun y => ((density g y).toNNReal : ℝ≥0∞) from rfl,
      restrict_withDensity hK.measurableSet,integrable_withDensity_iff_integrable_smul hm]
    refine integrable_congr (.of_forall fun y => ?_)
    exact congrArg (· • f y) (Real.coe_toNNReal _ (density_positive hg y).le)
  refine he.trans ⟨fun h => ?_,fun h => locallyIntegrable_mul h (density_continuous hg)⟩
  have hi := locallyIntegrable_mul h ((density_continuous hg).inv₀ fun y =>
    (density_positive hg y).ne')
  refine hi.congr (.of_forall fun y => ?_)
  exact inv_smul_smul₀ (density_positive hg y).ne' _

variable {F : Field X V 1} {f : X → V}

/-- The divergence as an integral in coordinates. -/
theorem divergence_refl [FiniteDimensional ℝ V]
    (hF : ∀ j, LocallyIntegrable (entry ξ F fun _ => j)) (w : Tests X V) :
    divergence hg F w = -∑ i, ∑ j, ∫ y,
      ⟪flux g y i j • components F y j,fderiv ℝ w.val y (axis i)⟫ := by
  letI := FiniteDimensional.complete ℝ V
  have hw : ContDiff ℝ ∞ w.val := contMDiff_iff_contDiff.mp (Tests.smooth w)
  have hi (i j : Fin 3) := (integral_inner_expand (stdOrthonormalBasis ℝ V)
    (locallyIntegrable_mul (hF j) (flux_smooth hg i j).continuous)
    (ψ := fun y => fderiv ℝ w.val y (axis i))
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((Tests.compact w).fderiv_apply (𝕜 := ℝ) (axis i))).1
  rw [divergence,integral_density hg]
  refine congrArg Neg.neg (Eq.trans ?_ ((integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j).trans
      (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j)))
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [pair_refl hg,Finset.sum_comm,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_differential,matrix_inverse_symm hg y j i,flux_entry,real_inner_smul_left,mul_assoc]

/-- The equivalence for locally integrable components. -/
theorem hasDivergence_iff [FiniteDimensional ℝ V]
    (hF : ∀ j, LocallyIntegrable (entry ξ F fun _ => j)) (hf : LocallyIntegrable f) :
    HasDivergence hg F f ↔ CoordinateDivergence g F f := by
  letI := FiniteDimensional.complete ℝ V
  have hA (i j : Fin 3) : LocallyIntegrable fun y => flux g y i j • components F y j :=
    locallyIntegrable_mul (hF j) (flux_smooth hg i j).continuous
  have hρ : LocallyIntegrable fun y => density g y • f y :=
    locallyIntegrable_mul hf (density_continuous hg)
  have hr (w : Tests X V) : ∫ y, ⟪f y,w.val y⟫ ∂volumeMeasure hg =
      ∫ y, ⟪density g y • f y,w.val y⟫ := by
    rw [integral_density hg]
    exact integral_congr_ae (.of_forall fun y => (real_inner_smul_left _ _ _).symm)
  constructor
  · intro h φ
    refine ext_inner_right ℝ fun e => ?_
    let w : Tests X V := ⟨fun y => φ y • e,
      (φ.contDiff.smul contDiff_const).contMDiff,φ.hasCompactSupport.smul_right⟩
    have hd (y : X) (i : Fin 3) : fderiv ℝ w.val y (axis i) = fderiv ℝ φ y (axis i) • e := by
      have h₁ := (φ.contDiff.differentiable (by simp) y).hasFDerivAt.smul_const e
      exact (DFunLike.congr_fun h₁.fderiv (axis i : X)).trans rfl
    have hh := h w
    rw [divergence_refl hg hF,hr] at hh
    rw [testFlux_top,inner_neg_left,sum_inner,
      ← (integral_inner_smul hρ φ.continuous φ.hasCompactSupport e).2]
    refine Eq.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)) hh
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (integral_inner_smul (hA i j) (φ := fun y => fderiv ℝ φ y (axis i))
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (axis i)) e).2]
    exact integral_congr_ae (.of_forall fun y => congrArg _ (hd y i).symm)
  · intro h w
    have hw : ContDiff ℝ ∞ w.val := contMDiff_iff_contDiff.mp (Tests.smooth w)
    let b := stdOrthonormalBasis ℝ V
    let φ (k) : Elliptic.Test ⊤ := ⟨fun y => ⟪b k,w.val y⟫,contDiff_const.inner ℝ hw,
      (Tests.compact w).comp_left (g := fun v => ⟪b k,v⟫) (inner_zero_right _),fun _ _ => trivial⟩
    have hd (k) (y : X) (i : Fin 3) : fderiv ℝ (φ k) y (axis i) =
        ⟪b k,fderiv ℝ w.val y (axis i)⟫ := by
      have h₁ := (innerSL ℝ (b k)).hasFDerivAt.comp y (hw.differentiable (by simp) y).hasFDerivAt
      exact DFunLike.congr_fun h₁.fderiv (axis i : X)
    rw [divergence_refl hg hF,hr,(integral_inner_expand b hρ hw.continuous (Tests.compact w)).2]
    have hk (k) : ⟪∫ y, ⟪b k,w.val y⟫ • density g y • f y,b k⟫ =
        -∑ i, ∑ j, ⟪∫ y, ⟪b k,fderiv ℝ w.val y (axis i)⟫ •
          (flux g y i j • components F y j),b k⟫ := by
      have hh : ⟪-testFlux (flux g) (components F) (φ k),b k⟫ =
          ⟪∫ y, φ k y • (density g y • f y),b k⟫ := congrArg (⟪·,b k⟫) (h (φ k))
      rw [testFlux_top,inner_neg_left,sum_inner] at hh
      refine hh.symm.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
      rw [sum_inner]
      simp only [hd]
    simp only [hk]
    conv_rhs => rw [Finset.sum_neg_distrib,Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (integral_inner_expand b (hA i j) (ψ := fun y => fderiv ℝ w.val y (axis i))
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((Tests.compact w).fderiv_apply (𝕜 := ℝ) (axis i))).2

/-- The equivalence for a locally square-integrable one-form. -/
theorem coordinate_divergence [FiniteDimensional ℝ V] (hF : LocalSobolev 0 F)
    (hf : LocallyIntegrable f (volumeMeasure hg)) :
    HasDivergence hg F f ↔ CoordinateDivergence g F f :=
  hasDivergence_iff hg (fun _ => locallyIntegrableOn_univ.mp
    (hF ξ refl_chart _).localL2.locallyIntegrable) ((locallyIntegrable_density hg).mp hf)

end Curvature.Coulomb
