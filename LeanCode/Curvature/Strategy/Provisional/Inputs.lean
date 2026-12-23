import Curvature.Strategy.Provisional.Bounds
import Curvature.Strategy.Provisional.Exterior
import Curvature.Strategy.Framed.Prefix
import Curvature.Strategy.NormalGraph.Collars
import Curvature.Strategy.Provisional.Orientation
import Curvature.Elliptic.Space.Approximation

/-!
# Provisional inputs on a prefix

Definition 152.4, `st:fd152-2:inputs`. The common choices are a preparation of the initial cap
together with one selected inverse witness. Inputs are provisional data for these choices with
`1/2 ≤ n ≤ 1`, bounded second form, bounded first and second spatial derivatives of `(n,g)`, a
`C¹` path of `1 - n` in the homogeneous space and a continuous path of the curvature in `H¹`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open scoped Sobolev.Homogeneous
open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open Coulomb.Window (SobolevPath)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (curvatureArray)
open Optical
open Optical.Lapse (Framed slab)
open Parabolic (spatialDeriv)
open Sobolev (ScalarEnergy classicalGradient)
open Sobolev.Homogeneous (DotH1 Gradients)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S r d e : ℝ}

/-- The preparation of the initial cap with one uniform selected inverse witness. The Fourier and
heat profiles are part of the preparation. -/
structure Choices (p : Parameters A) extends Preparation p where
  inverse : InverseWitness toPreparation

theorem exists_choices (Q : PreparedInitial.Seed.Choices p) (R : Initial.ForcedStrip.Types)
    (B : Initial.StripSelection.Frame) :
    ∃ P : Choices p, P.seed = Q ∧ P.types = R ∧ P.basis = B := by
  obtain ⟨P,hP⟩ := exists_preparation Q R B
  exact ⟨⟨P,Classical.choice (exists_inverse P)⟩,hP⟩

section Paths
variable (B : Framed S)

/-- `1 - n` is a `C¹` path in `Ḣ¹(dx)`, realized in `L⁶`, over the closed interval. -/
def HomogeneousPath : Prop := ∃ w : ℝ → DotH1 ℝ ℝ, ContDiffOn ℝ 1 w (Icc 0 S) ∧
  ∀ t ∈ Icc 0 S, (w t).value =ᵐ[volume] fun x => 1 - B.n (t,x)

/-- The curvature in the basis `(T,∂₁,∂₂,∂₃)` is a continuous path in `H¹(dx)`. -/
def CurvaturePath : Prop := SobolevPath 0 S 0 1 (curvatureArray B)

variable {B}

/-- The path is `C¹` in the sum of the `L⁶` norm and the gradient norm. -/
theorem HomogeneousPath.energy (h : HomogeneousPath B) : B.EnergyPath := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨fun t => ProductSlab.energyL (w t),ProductSlab.energyL.contDiff.comp_contDiffOn hw,
    fun t ht => ?_⟩
  change ⇑(ScalarEnergy.value (ProductSlab.energy (w t))) =ᵐ[volume] _
  rw [ProductSlab.energy_value]
  exact he t ht

/-- The spatial gradient of the lapse is a `C¹` path in `L²(dx)`. -/
theorem HomogeneousPath.gradient (h : HomogeneousPath B) : B.GradientPath := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨fun t => -ProductSlab.gradientL (w t),
    (ProductSlab.gradientL.contDiff.comp_contDiffOn hw).neg,fun t ht => ?_⟩
  have hs : ContDiff ℝ ∞ fun x : ChartSpace => B.n (t,x) :=
    contDiffOn_univ.mp (B.lapse_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨ht,mem_univ x⟩)
  have hg : classicalGradient (fun x : ChartSpace => 1 - B.n (t,x)) =
      fun x => -classicalGradient (fun x => B.n (t,x)) x := by
    funext x
    ext j
    simp [classicalGradient,fderiv_const_sub]
  have hv : Sobolev.HasWeakGradient ⊤ (fun x : ChartSpace => 1 - B.n (t,x))
      (classicalGradient fun x => 1 - B.n (t,x)) :=
    Elliptic.classical_weak_gradient (V := ℝ) (contDiff_const.sub hs)
  have hu := (Elliptic.WeakGradient.congr_top (w t).weak (he t ht) .rfl).unique hv
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hu
  change ⇑(-(w t).gradient) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_neg (w t).gradient,hu] with x h₁ h₂
  rw [h₁,Pi.neg_apply,h₂,hg,neg_neg]

theorem HomogeneousPath.cut (h : HomogeneousPath B) (hr : r ∈ Ioc 0 S) :
    HomogeneousPath (cut B hr) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.mono (Icc_subset_Icc_right hr.2),fun t ht => he t ⟨ht.1,ht.2.trans hr.2⟩⟩

theorem CurvaturePath.cut (h : CurvaturePath B) (hr : r ∈ Ioc 0 S) :
    CurvaturePath (cut B hr) := by
  obtain ⟨F,hF,he⟩ := h
  rw [Connection.Buffer.Path,if_neg (hr.1.trans_le hr.2).ne] at hF
  refine ⟨F,?_,fun t ht => ?_⟩
  · rw [Connection.Buffer.Path,if_neg hr.1.ne]
    exact hF.mono (Icc_subset_Icc_right hr.2)
  · refine (he t ⟨ht.1,ht.2.trans hr.2⟩).trans (Eq.eventuallyEq (funext fun x => ?_))
    exact congrArg (WithLp.toLp 2) (funext fun a => (cut_four B hr ⟨ht,mem_univ x⟩ _ _ _ _).symm)

end Paths

/-- **Definition** `st:fd152-2:inputs`. Provisional inputs over `[0,S]` for the common choices. -/
structure Inputs (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (S d : ℝ) (z : Sizes) extends ProvisionalData P.toPreparation D hs S d z where
  half : ∀ y ∈ slab S, 1/2 ≤ n y
  second_bounded : ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 S) (x : ChartSpace),
    Green.LogLapse.K (toFramed.leaf_riemannian ht) (toFramed.leafK t) x ≤ C
  derivatives : ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x : ChartSpace,
    max ‖spatialDeriv n (t,x)‖ ‖spatialDeriv g (t,x)‖ ≤ C ∧
      max ‖spatialDeriv (spatialDeriv n) (t,x)‖ ‖spatialDeriv (spatialDeriv g) (t,x)‖ ≤ C
  lapse_path : HomogeneousPath toFramed
  curvature_path : CurvaturePath toFramed

namespace Inputs

variable {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- The product is oriented by its adapted frame. -/
def orientation : I.product.Oriented := oriented I.toFramed

/-- The transported phases of the inputs have the cap values required of exterior data. -/
theorem capValues : CapValues P.toPreparation D hs I.transported where
  metric := I.initial.metric
  second x u v := (I.product_k (0,x) u v).trans (I.initial.second x u v)
  incoming := I.initial.incoming
  outgoing := I.initial.outgoing

theorem lapse_mem {y : ChartPoint} (hy : y ∈ slab S) : I.n y ∈ Icc (1/2:ℝ) 1 :=
  ⟨I.half y hy,I.lapse y hy⟩

/-- The inputs on a shorter positive prefix, with unchanged sizes. -/
def restrict (hr : r ∈ Ioc 0 S) : Inputs P D hs r d z where
  toProvisionalData := I.toProvisionalData.restrict hr
  half y hy := I.half y (slab_subset hr.2 hy)
  second_bounded := by
    obtain ⟨C,hC⟩ := I.second_bounded
    refine ⟨C,fun t ht x => ?_⟩
    refine le_of_eq_of_le ?_ (hC t ⟨ht.1,ht.2.trans hr.2⟩ x)
    change Green.LogLapse.K _ ((cut I.toFramed hr).leafK t) x = _
    rw [cut_leafK I.toFramed hr ht]
    rfl
  derivatives := by
    obtain ⟨C,hC⟩ := I.derivatives
    exact ⟨C,fun t ht => hC t ⟨ht.1,ht.2.trans hr.2⟩⟩
  lapse_path := I.lapse_path.cut hr
  curvature_path := I.curvature_path.cut hr

/-- The inputs with a larger distortion bound. -/
def weaken (h : d ≤ e) : Inputs P D hs S e z where
  toProvisionalData := I.toProvisionalData.weaken h
  half := I.half
  second_bounded := I.second_bounded
  derivatives := I.derivatives
  lapse_path := I.lapse_path
  curvature_path := I.curvature_path

end Inputs
end Curvature.Strategy.Provisional
