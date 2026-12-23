import Curvature.Coulomb.Window.CoordinateDivergence

/-!
# The divergence of a weakly differentiable one-form

Second part of `st:fm043-1:coordinate-divergence`. The divergence identity for the gradient of
the coordinate `xᵃ` gives `∂ᵢ qⁱᵃ = -qⁱʲ Γᵃᵢⱼ`. With the weak product rule the divergence of `F`
is represented by `tr_g ∇F`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients)
open Chart (christoffel gram)
open CoordinateDensity (matrix density form)
open Sobolev (HasWeakDeriv axis testD testD_cons testD_nil)
open Elliptic (testFlux)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : BilinearField I X}

/-- The Christoffel symbol `Γᵃᵢⱼ` in the global chart. -/
def symbol (g : BilinearField I X) (a i j : Fin 3) (y : X) : ℝ :=
  axes.dualBasis a (christoffel (form g) y (axes i) (axes j))

theorem slots_refl (F : Field X V 1) (i j : Fin 3) (y : X) :
    slots g ξ F i (fun _ => j) y = ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y := by
  rw [slots,Fin.sum_univ_one,coefficients_refl]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show update (fun _ : Fin 1 => j) 0 a = fun _ => a from
    funext fun k => by rw [Fin.fin_one_eq_zero k,update_self]]
  rfl

variable (hg : IsRiemannian I g)
include hg

theorem symbol_smooth (a i j : Fin 3) : ContDiff ℝ ∞ (symbol g a i j) := by
  have hs := (CoordinateDensity.metric_on hg).smooth_christoffel
  have h := contDiffOn_univ.mp ((hs.clm_apply contDiffOn_const).clm_apply
    (contDiffOn_const (c := axes j)) : ContDiffOn ℝ ∞ (fun y => christoffel (form g) y (axes i)
      (axes j)) univ)
  exact (LinearMap.toContinuousLinearMap (axes.dualBasis a)).contDiff.comp h

/-- The formula `∂ᵢ qⁱᵃ = -qⁱʲ Γᵃᵢⱼ`. -/
theorem flux_derivative (a : Fin 3) (y : X) :
    ∑ i, fderiv ℝ (fun z => flux g z i a) y (axis i) =
      -∑ i, ∑ j, flux g y i j * symbol g a i j y := by
  let G := form g
  have hG : Chart.IsMetricOn G univ := CoordinateDensity.metric_on hg
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let α : X →L[ℝ] ℝ := (b.toBasis.coord a).toContinuousLinearMap
  let Y : X → X := fun z => (G z).inverse α
  have hY : ContDiff ℝ ∞ Y := contDiffOn_univ.mp (hG.smooth_inverse.clm_apply contDiffOn_const)
  have hb (i : Fin 3) : b.toBasis i = axis i := axes_axis i
  have hρ (z : X) : metricDensity b (G z) = density g z :=
    (CoordinateDensity.density_eq hg z).symm
  have h := hG.divergence_density (mem_univ y) b (hY.differentiable (by simp) y)
  rw [Chart.traceL_eq_sum _ b.toBasis,Chart.traceL_eq_sum _ b.toBasis] at h
  have hr (i : Fin 3) : b.toBasis.repr (fderiv ℝ (fun z => metricDensity b (G z) • Y z) y
      (b.toBasis i)) i = fderiv ℝ (fun z => flux g z i a) y (axis i) := by
    let L : X →L[ℝ] ℝ := (b.toBasis.coord i).toContinuousLinearMap
    have hd : DifferentiableAt ℝ (fun z => metricDensity b (G z) • Y z) y := by
      simp only [hρ]
      exact ((CoordinateDensity.density_smooth hg).smul hY).differentiable (by simp) y
    have hc := (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    have he : (L ∘ fun z => metricDensity b (G z) • Y z) = fun z => flux g z i a := by
      funext z
      change L (metricDensity b (G z) • Y z) = _
      rw [map_smul,hρ,smul_eq_mul,flux_entry]
      exact congrArg (density g z * ·) (hG.cometric_eq_inv_gram (mem_univ z) b.toBasis i a)
    rw [he] at hc
    rw [hc,hb]
    rfl
  simp only [hr] at h
  rw [← h,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG.coord_inverse_gram (mem_univ y) b.toBasis,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hα (w : X) : G y (Y y) w = α w := by
    rw [show G y (Y y) = α from (hG.invertible y (mem_univ y)).self_apply_inverse α]
  have hd : fderiv ℝ Y y (b.toBasis i) =
      -(G y).inverse (fderiv ℝ G y (b.toBasis i) (Y y)) := by
    have h₁ : HasFDerivAt (fun z => (G z).inverse) (fderiv ℝ (fun z => (G z).inverse) y) y :=
      ((hG.smooth_inverse.contDiffAt univ_mem).differentiableAt (by simp)).hasFDerivAt
    rw [← hG.inverse_deriv (mem_univ y)]
    exact DFunLike.congr_fun (h₁.clm_apply (hasFDerivAt_const α y)).fderiv (b.toBasis i) |>.trans
      (by simp)
  have hk : G y (fderiv ℝ Y y (b.toBasis i) + christoffel G y (Y y) (b.toBasis i))
      (b.toBasis j) = -α (christoffel G y (b.toBasis i) (b.toBasis j)) := by
    rw [map_add,hd,map_neg,(hG.invertible y (mem_univ y)).self_apply_inverse,add_apply,
      neg_apply,hG.compatible (mem_univ y),hG.christoffel_symm (mem_univ y) (Y y),← hα]
    ring
  change _ * G y (fderiv ℝ Y y (b.toBasis i) + christoffel G y (Y y) (b.toBasis i))
    (b.toBasis j) * _ = _
  rw [hk,hρ,flux_entry,symbol,Basis.dualBasis_apply]
  change (matrix g y)⁻¹ i j * _ * _ = _
  change _ = -(density g y * (matrix g y)⁻¹ i j *
    b.toBasis.repr (christoffel G y (b.toBasis i) (b.toBasis j)) a)
  rw [show α (christoffel G y (b.toBasis i) (b.toBasis j)) =
    b.toBasis.repr (christoffel G y (b.toBasis i) (b.toBasis j)) a from rfl]
  ring

variable {F : Field X V 1}

/-- The contraction of the components of `∇F` formed from the weak partials of `F`. -/
theorem weak_trace {D : Fin 3 → Fin 3 → X → V} (h : ∀ i j,
    HasWeakDeriv volume ⊤ [axis i] (entry ξ F fun _ => j) (D i j)) :
    let f := fun y => ∑ i, ∑ j, (matrix g y)⁻¹ i j •
      (D i j y - ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y)
    LocallyIntegrable f ∧ CoordinateDivergence g F f := by
  intro f
  have hF (j : Fin 3) : LocallyIntegrable (entry ξ F fun _ => j) :=
    locallyIntegrableOn_univ.mp (h 0 j).source
  have hD (i j : Fin 3) : LocallyIntegrable (D i j) := locallyIntegrableOn_univ.mp (h i j).target
  have hq (i j : Fin 3) := flux_smooth hg i j
  have hρ (y : X) : density g y • f y = (∑ i, ∑ j, flux g y i j • D i j y) +
      ∑ i, ∑ j, fderiv ℝ (fun z => flux g z i j) y (axis i) • entry ξ F (fun _ => j) y := by
    have h₁ : ∑ i, ∑ j, fderiv ℝ (fun z => flux g z i j) y (axis i) • entry ξ F (fun _ => j) y =
        -∑ i, ∑ j, flux g y i j • ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul,flux_derivative hg,Finset.smul_sum,smul_smul,neg_smul,
        Finset.sum_neg_distrib]
      refine congrArg Neg.neg ?_
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h₁,← sub_eq_add_neg,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← smul_sub,smul_smul,flux_entry]
  have hT (i j : Fin 3) : LocallyIntegrable fun y => flux g y i j • D i j y :=
    locallyIntegrable_mul (hD i j) (hq i j).continuous
  have hS (i j : Fin 3) : LocallyIntegrable fun y =>
      fderiv ℝ (fun z => flux g z i j) y (axis i) • entry ξ F (fun _ => j) y :=
    locallyIntegrable_mul (hF j) (((hq i j).continuous_fderiv (by simp)).clm_apply
      continuous_const)
  constructor
  · have hs : LocallyIntegrable fun y => density g y • f y := by
      simp only [hρ]
      exact (locallyIntegrable_finsetSum _ fun i _ => locallyIntegrable_finsetSum _ fun j _ =>
        hT i j).add (locallyIntegrable_finsetSum _ fun i _ =>
          locallyIntegrable_finsetSum _ fun j _ => hS i j)
    refine (locallyIntegrable_mul hs ((density_continuous hg).inv₀ fun y =>
      (density_positive hg y).ne')).congr (.of_forall fun y => ?_)
    exact inv_smul_smul₀ (density_positive hg y).ne' _
  · intro φ
    have hp (i j : Fin 3) : -∫ y, fderiv ℝ φ y (axis i) • (flux g y i j • components F y j) =
        (∫ y, φ y • (flux g y i j • D i j y)) + ∫ y, φ y •
          (fderiv ℝ (fun z => flux g z i j) y (axis i) • entry ξ F (fun _ => j) y) := by
      let ψ : Elliptic.Test ⊤ := ⟨fun y => φ y * flux g y i j,φ.contDiff.mul (hq i j),
        φ.hasCompactSupport.mul_right,fun _ _ => trivial⟩
      have hd (y : X) : fderiv ℝ ψ y (axis i) = φ y * fderiv ℝ (fun z => flux g z i j) y (axis i) +
          flux g y i j * fderiv ℝ φ y (axis i) := by
        have h₁ := (φ.contDiff.differentiable (by simp) y).hasFDerivAt.mul
          ((hq i j).differentiable (by simp) y).hasFDerivAt
        exact DFunLike.congr_fun h₁.fderiv (axis i : X)
      have he := (h i j).equation ψ
      simp only [testD_cons,testD_nil,List.length_singleton,pow_one,neg_smul,one_smul] at he
      have hi₁ := integrable_test (hS i j) φ
      have hi₂ : Integrable fun y => fderiv ℝ φ y (axis i) • (flux g y i j • components F y j) :=
        (locallyIntegrable_mul (hF j) (hq i j).continuous).integrable_smul_left_of_hasCompactSupport
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
          (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (axis i))
      have h₂ : ∫ y, φ y • (flux g y i j • D i j y) = ∫ y, ψ y • D i j y :=
        integral_congr_ae (.of_forall fun y => smul_smul _ _ _)
      have h₃ : ∫ y, fderiv ℝ ψ y (axis i) • entry ξ F (fun _ => j) y =
          (∫ y, φ y • (fderiv ℝ (fun z => flux g z i j) y (axis i) •
            entry ξ F (fun _ => j) y)) +
          ∫ y, fderiv ℝ φ y (axis i) • (flux g y i j • components F y j) := by
        rw [← integral_add hi₁ hi₂]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [hd,add_smul,smul_smul,smul_smul,mul_comm (flux g y i j)]
        rfl
      rw [h₂,he,h₃]
      abel
    rw [testFlux_top]
    simp only [← Finset.sum_neg_distrib,hp,hρ,smul_add,Finset.smul_sum]
    have k₁ (i j : Fin 3) := integrable_test (hT i j) φ
    have k₂ (i j : Fin 3) := integrable_test (hS i j) φ
    rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k₁ i j)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k₂ i j),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k₁ i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k₂ i j,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => k₁ i j,integral_finsetSum _ fun j _ => k₂ i j,
      ← Finset.sum_add_distrib]

/-- The divergence is represented by the trace of the weak covariant derivative. -/
theorem hasDivergence_trace [FiniteDimensional ℝ V] {G : Field X V 2} (h : WeakCov g F G) :
    LocallyIntegrable (traceForm hg G) (volumeMeasure hg) ∧
      HasDivergence hg F (traceForm hg G) := by
  have hw (i j : Fin 3) : HasWeakDeriv volume ⊤ [axis i] (entry ξ F fun _ => j) fun y =>
      entry ξ G ![i,j] y + ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y := by
    have hh := h ξ refl_chart i fun _ => j
    simp only [slots_refl] at hh
    rw [show (Fin.cons i fun _ => j : Fin 2 → Fin 3) = ![i,j] from
      funext fun k => by fin_cases k <;> rfl] at hh
    exact hh
  obtain ⟨hf,hd⟩ := weak_trace hg hw
  have he : (fun y => ∑ i, ∑ j, (matrix g y)⁻¹ i j • (entry ξ G ![i,j] y +
      ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y -
        ∑ a, symbol g a i j y • entry ξ F (fun _ => a) y)) = traceForm hg G := by
    funext y
    simp only [add_sub_cancel_right]
    exact (traceForm_refl hg G y).symm
  rw [he] at hf hd
  exact ⟨(locallyIntegrable_density hg).mpr hf,(hasDivergence_iff hg
    (fun j => locallyIntegrableOn_univ.mp (hw 0 j).source) hf).mpr hd⟩

end Curvature.Coulomb
