import Curvature.Coulomb.Data.Coordinate
import Curvature.Coulomb.Data.Family
import Curvature.Coulomb.Data.Frames
import Curvature.Geometry.BorelNorm.Jets

/-!
# The geometry of a leaf of a normal product

Part of `st:fm042-1:classical-buffer-data`. On the leaf `{r} × ℝ³` of `-n²dt² + g(t)` the induced
metric is `g(r)`, the second form is `k(X,Y) = -𝐠(D_X T,Y)` and `a = D_T T` is tangent. These
are smooth on the leaf, also at a time face. The spacetime curvature and its covariant derivative
are measured by the observer metric `𝐠 + 2T♭ ⊗ T♭` in every index.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

local notation "I" => 𝓘(ℝ, X)

section Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]

/-- A field of bilinear forms as a scalar field with two slots. -/
def formField (B : BilinearField I M) : Field M ℝ 2 := fun p =>
  MultilinearMap.mk' (fun v : Fin 2 → TangentSpace I p => B p (v 0) (v 1))
    (fun v j x y => by fin_cases j <;> simp [update])
    (fun v j c x => by fin_cases j <;> simp [update])

omit [IsManifold I ∞ M] in
@[simp] theorem formField_apply (B : BilinearField I M) (p : M)
    (v : Fin 2 → TangentSpace I p) : formField B p v = B p (v 0) (v 1) := rfl

theorem formField_smooth {B : BilinearField I X}
    (hB : ∀ u v : X, ContDiff ℝ ∞ fun x => B x u v) : Smooth (formField B) := by
  have hb : ContDiff ℝ ∞ (fun x => B x : X → X →L[ℝ] X →L[ℝ] ℝ) :=
    contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => hB u v
  refine ⟨fun W _ ho Y hY p hp => contMDiffWithinAt_section.mpr ?_⟩
  have hy (j : Fin 2) : ContDiffOn ℝ ∞ (fun x : X => Y j x : X → X) W :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => Y j x)).mp (hY j)
  exact ((hb.contDiffOn.clm_apply (hy 0)).clm_apply (hy 1)).contMDiffOn p hp

end Forms

namespace Leaf

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} (P : SlabMetric J) (r : J)

/-- The metric `g(r)`. -/
def metric : BilinearField I X := fun x => P.h (r.val,x)

theorem riemannian : IsRiemannian I (metric P r) :=
  NormalizedPhase.riemannian_of_smooth (H := fun x => P.h (r.val,x))
    (P.smooth_h.spatial r.property) (fun x => P.h_symm (p := (r.val,x)) ⟨r.property,mem_univ _⟩)
    fun x => P.h_pos (p := (r.val,x)) ⟨r.property,mem_univ _⟩

/-- The future unit normal T. -/
abbrev T (q : J × X) : TangentSpace A q := normal A P.field (cutClock J) q

theorem T_unit (q : J × X) : P.field q (T P q) (T P q) = -1 := normal_unit (P.timelike q)

theorem T_smooth : SmoothField A (T P) :=
  P.lorentzian.toSmoothMetric.smooth_normal cut_clock P.timelike

/-- The metric `g(r)` is induced by the spacetime metric. -/
theorem induced : inducedField I A (slice r) P.field = metric P r := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inducedField_apply,SlabMetric.field_apply,slice_deriv,slice_deriv,P.metric_apply]
  simp only [mul_zero,zero_add]
  rfl

/-- The covariant derivative `X ↦ D_X T`. -/
def shape (q : J × X) : TangentSpace A q →L[ℝ] TangentSpace A q :=
  P.lorentzian.toSmoothMetric.vectorDerivative (T P) q

/-- The second form `k(X,Y) = -𝐠(D_X T,Y)` on vectors tangent to the leaf. -/
def second : BilinearField I X := inducedField I A (slice r) fun q => -(P.field q).comp (shape P q)

theorem second_apply (x : X) (u v : TangentSpace I x) : second P r x u v =
    P.lorentzian.toSmoothMetric.secondForm (cutClock J) (slice r x)
      (mfderiv I A (slice r) x u) (mfderiv I A (slice r) x v) := rfl

/-- The tangent field a with `a = D_T T`. -/
def acceleration (x : X) : X := (dι (slice r x) (shape P (slice r x) (T P (slice r x)))).2

/-- The field `D_T T` is orthogonal to T, so it is tangent to the leaf. -/
theorem acceleration_tangent (x : X) : mfderiv I A (slice r) x (acceleration P r x) =
    shape P (slice r x) (T P (slice r x)) := by
  set q := slice r x
  have hd := P.lorentzian.toSmoothMetric.pair_deriv (T_smooth P) (T_smooth P) q (T P q)
  have hc : (fun q => P.field q (T P q) (T P q)) = fun _ => (-1:ℝ) := funext (T_unit P)
  have hz : mvfderiv A (fun _ : J × X => (-1:ℝ)) q (T P q) = 0 := by
    rw [mvfderiv,mfderiv_const]
    rfl
  rw [hc,hz,P.lorentzian.symm q _ (T P q)] at hd
  have ho : P.field q (T P q) (shape P q (T P q)) = 0 := by
    change 0 = P.field q (T P q) (shape P q (T P q)) + P.field q (T P q) (shape P q (T P q)) at hd
    linarith
  rw [SlabMetric.field_apply,P.normal_eq,P.T_pair (incl_mem q)] at ho
  have h₀ : (dι q (shape P q (T P q))).1 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp ho)).resolve_left (P.n_pos (incl_mem q)).ne'
  apply (incl_invertible q).injective
  rw [slice_deriv]
  exact Prod.ext h₀.symm rfl

section Smooth

variable {F : J × X → ℝ} {Y : ∀ q : J × X, TangentSpace A q}

/-- A smooth function of the product is smooth on each leaf. -/
theorem restrict_smooth (hF : SmoothScalar A F) : ContDiff ℝ ∞ fun x => F (slice r x) := by
  have h := hF.comp (chartExtensions_of_smooth (slice_smooth r))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨f,U,R⟩ := h x x (mem_extChartAt_source x)
  refine (R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)).congr_of_eventuallyEq ?_
  filter_upwards [R.isOpen.mem_nhds R.mem] with y hy
  exact (R.agrees y (by simp) hy).symm

/-- The components of a smooth vector field are smooth on each leaf. -/
theorem components_smooth (hY : SmoothField A Y) (l : Event →L[ℝ] ℝ) :
    ContDiff ℝ ∞ fun x => l (dι (slice r x) (Y (slice r x))) := by
  have hl : Slab.Smooth J.carrier l := fun z _ => Slab.germ_iff.mpr
    ⟨univ,l,isOpen_univ,mem_univ z,l.contDiff.contDiffOn,fun _ _ => rfl⟩
  have h := restrict_smooth r ((smooth_scalar hl).directional hY)
  have he : (fun x : X => mvfderiv A (l ∘ incl : J × X → ℝ) (slice r x) (Y (slice r x))) =
      fun x => l (dι (slice r x) (Y (slice r x))) := funext fun x => by
    have hd := (l.hasFDerivAt.hasMFDerivAt (x := incl (slice r x))).comp (slice r x)
      (incl_mdifferentiable (slice r x))
    exact DFunLike.congr_fun hd.mfderiv (Y (slice r x))
  rwa [he] at h

/-- The coordinate field with constant components `(0,u)`. -/
def constant (u : X) (q : J × X) : TangentSpace A q := (dι q).inverse (0,u)

theorem dι_constant (u : X) (q : J × X) : dι q (constant u q) = (0,u) :=
  (incl_invertible q).self_apply_inverse _

theorem constant_smooth (u : X) : SmoothField A (constant (J := J) u) :=
  SlabMetric.smooth_field (F := fun _ => ((0:ℝ),u)) (fun z _ => Slab.germ_iff.mpr
    ⟨univ,_,isOpen_univ,mem_univ z,contDiffOn_const,fun _ _ => rfl⟩) (dι_constant u)

theorem constant_slice (u x : X) : constant u (slice r x) = mfderiv I A (slice r) x u :=
  (incl_invertible (slice r x)).injective ((dι_constant u _).trans (slice_deriv r x u).symm)

theorem second_smooth (u v : X) : ContDiff ℝ ∞ fun x => second P r x u v := by
  have h := restrict_smooth r (P.lorentzian.toSmoothMetric.smooth_pair
    (P.lorentzian.toSmoothMetric.smooth_vectorDerivative transitions (constant_smooth u)
      (T_smooth P)) (constant_smooth v)).neg
  simp only [constant_slice] at h
  exact h

theorem acceleration_smooth : ContDiff ℝ ∞ (acceleration P r) := by
  have hs : SmoothField A fun q => shape P q (T P q) :=
    P.lorentzian.toSmoothMetric.smooth_vectorDerivative transitions (T_smooth P) (T_smooth P)
  refine contDiff_euclidean.mpr fun i => ?_
  exact components_smooth r hs
    ((EuclideanSpace.proj i : X →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X))

end Smooth

/-- The second form as a field with two slots. -/
def k : Field X ℝ 2 := formField (second P r)

/-- The field `n k`. -/
def nk : Field X ℝ 2 := fun x => P.n (r.val,x) • k P r x

theorem k_smooth : Smooth (k P r) := formField_smooth (second_smooth P r)

theorem nk_eq : nk P r = formField fun x => P.n (r.val,x) • second P r x := rfl

theorem nk_smooth : Smooth (nk P r) :=
  nk_eq P r ▸ formField_smooth fun u v => 
    (P.smooth_n.spatial r.property).smul (second_smooth P r u v)

/-- The length of `Dʲ𝐑` for the observer metric in every index. -/
def curvatureLength (j : ℕ) (x : X) : ℝ :=
  letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  P.lorentzian.observerNorm (T_unit P (slice r x))
    (P.lorentzian.toSmoothMetric.jetTensor j (slice r x))

/-- The sum of the norms on a leaf, for the leaf measure. -/
def bounds : ℝ≥0∞ :=
  let hg := riemannian P r
  let μ := volumeMeasure hg
  eLpNorm (curvatureLength P r 0) 2 μ + eLpNorm (curvatureLength P r 0) 3 μ +
    eLpNorm (curvatureLength P r 0) 6 μ + eLpNorm (curvatureLength P r 1) 2 μ +
    eLpNorm (length hg (k P r)) ⊤ μ + eLpNorm (length hg (k P r)) 2 μ +
    eLpNorm (length hg (k P r)) 6 μ + eLpNorm (length hg (cov hg.toSmoothMetric (k P r))) 2 μ +
    eLpNorm (vectorLength (metric P r) (acceleration P r)) ⊤ μ +
    eLpNorm (derivativeLength hg (acceleration P r)) 3 μ +
    eLpNorm (length hg (cov hg.toSmoothMetric (nk P r))) 3 μ

end Leaf
end Curvature.Coulomb
