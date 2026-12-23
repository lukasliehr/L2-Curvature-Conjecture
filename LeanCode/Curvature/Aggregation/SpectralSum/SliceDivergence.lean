import Curvature.Aggregation.SpectralSum.Slopes
import Curvature.Optical.HessianProjection.SliceOperators

/-!
# The slice divergence in the normal labels

For Lemma `st:fd147-1:tensor-annuli`. For a spatial field which is `C¹` along the slice,
`div_{g_t}V = ρ⁻¹∑_i∂_i(ρV^i)` with `ρ = √det g_t`. In an orthonormal frame it is the trace of
`∇V`. Hence `div(zN) = N(z) + z div N` is bounded by the slopes of `z` and `N` on the faces.
-/

open Filter Manifold MeasureTheory Set IsManifold
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Chart (traceL traceL_eq_sum)
open Optical.AngularGeometry (NormalSlab two)
open Optical.AngularGeometry.NormalSlab (coefficients_self)
open Optical.Buffer (SliceFrame)
open Optical.Canonical (onSlice sliceDiv sliceDiv_eq sliceDiv_trace)
open Optical.PhaseSlab (covE)
open SpectralSum

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "𝓢" => 𝓘(ℝ,Space)

/-- On the model space the components of a vector field are the field itself. -/
theorem SpectralSum.coords_self (V : ∀ y : Space, TangentSpace 𝓢 y) (x : Space) :
    Atlas.vectorCoords (chartAt Space x) V = fun y => V y := by
  funext y
  have h := Atlas.vectorCoords_apply (chart_mem_maximalAtlas («I» := 𝓢) (n := ∞) x)
    (show y ∈ (chartAt Space x).source from mem_univ _) V
  rw [Atlas.differential_apply] at h
  change _ = mfderiv 𝓢 𝓢 (id : Space → Space) y (V y) at h
  rw [mfderiv_id] at h
  exact h

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space} {z : ℝ × Space → Sphere → ℝ} {M : ℝ}

section Point

variable (hx : x.1 ∈ Icc 0 S)
include hx

/-- `div_{g_t}V = ρ⁻¹∑_i∂_i(ρV^i)`. -/
theorem sliceDiv_density {V : ℝ × Space → Space}
    (hV : ContDiffAt ℝ 1 (fun y => V (x.1,y)) x.2) : sliceDiv X.datum.slab V x =
      (X.rho x)⁻¹ * ∑ i, spaceD (fun y => X.rho y * V y i) x (unitVec i) := by
  let χ := chartAt Space x.2
  have hχ : χ ∈ maximalAtlas 𝓢 ∞ Space := chart_mem_maximalAtlas _
  have hg := X.datum.slab.riemannian x.1 hx
  have hV' : MDifferentiableAt 𝓢 (𝓢).tangent (T% (onSlice V x.1)) x.2 :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hV).mdifferentiableAt one_ne_zero
  have hd (y : Space) : metricDensity b₃ (Atlas.coefficients χ (X.datum.slab.h x.1) y) =
      X.rho (x.1,y) := by
    rw [coefficients_self,metricDensity_of_positive b₃ (hg.symm y) (hg.positive y)]
    rfl
  have hr : DifferentiableAt ℝ (fun y => X.rho (x.1,y)) x.2 :=
    (((SmoothAmp.of_space X.rho_smooth).slice hx ⟨EuclideanSpace.single 0 1,by simp⟩).differentiable
      (by simp)) x.2
  have h1 := hg.toSmoothMetric.divergence_formula hχ (mem_univ x.2) hV' b₃
  have h2 : (χ x.2 : Space) = x.2 := rfl
  have h3 : (fun y => metricDensity b₃ (Atlas.coefficients χ (X.datum.slab.h x.1) y) •
      Atlas.vectorCoords χ (onSlice V x.1) y) = fun y => X.rho (x.1,y) • V (x.1,y) :=
    funext fun y => by
      rw [hd]
      exact congrArg _ (congrFun (coords_self (onSlice V x.1) x.2) y)
  rw [h2,hd,h3,traceL_eq_sum _ (b₃).toBasis] at h1
  rw [sliceDiv_eq hx]
  refine h1.trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  have h4 := hr.smul (hV.differentiableAt one_ne_zero)
  have h5 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x.2 h4.hasFDerivAt).fderiv
  have h6 : (b₃).toBasis i = unitVec i := by
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rw [h6]
  exact (congrArg (fun L : Space →L[ℝ] ℝ => L (unitVec i)) h5).symm

/-- `div(fV) = V(f) + f div V`. -/
theorem sliceDiv_smul {f : ℝ × Space → ℝ} {V : ℝ × Space → Space}
    (hf : ContDiffAt ℝ 1 (fun y => f (x.1,y)) x.2) (hV : ContDiffAt ℝ 1 (fun y => V (x.1,y)) x.2) :
    sliceDiv X.datum.slab (fun y => f y • V y) x =
      spaceD f x (V x) + f x * sliceDiv X.datum.slab V x := by
  have hV' : MDifferentiableAt 𝓢 (𝓢).tangent (T% (onSlice V x.1)) x.2 :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hV).mdifferentiableAt one_ne_zero
  have hf' : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) (fun y => f (x.1,y)) x.2 :=
    mdifferentiableAt_iff_differentiableAt.mpr (hf.differentiableAt one_ne_zero)
  have h1 := Optical.HessianProjection.divergence_smul
    (X.datum.slab.riemannian x.1 hx).toSmoothMetric hf' hV'
  have h2 : mvfderiv 𝓢 (fun y => f (x.1,y)) x.2 (V x) = spaceD f x (V x) :=
    congrArg (fun L : Space →L[ℝ] ℝ => L (V x)) mfderiv_eq_fderiv
  rw [sliceDiv_eq hx,sliceDiv_eq hx,add_comm,← h2]
  exact h1

/-- `div V = ∑_k g_t(∇_{E_k}V,E_k)`. -/
theorem sliceDiv_frame (F : SliceFrame X.datum.slab) {V : ℝ × Space → Space}
    (hV : ContDiffOn ℝ ∞ V (closedSlab S)) : sliceDiv X.datum.slab V x =
      ∑ k, X.datum.slab.slice x (covE X.datum.slab x V ((0:ℝ),F.E k x)) (F.E k x) := by
  obtain ⟨e,he,ho⟩ := F.exists_basis_at hx
  rw [sliceDiv_trace hx (X.spatial_field hV),LinearMap.trace_eq_matrix_trace ℝ e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,← ho.coord,he]
  rfl

end Point

/-! ### The normal field -/

/-- The entries `g_t(∇_{E_i}N,E_k)`. -/
def normalEntry (F : SliceFrame X.datum.slab) (i k : Fin 3) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  X.datum.slab.slice x (covE X.datum.slab x (fun q => X.N q θ) ((0:ℝ),F.E i x)) (F.E k x)

/-- `E_ig_t(N,E_k) = g_t(∇_{E_i}N,E_k) + ∑_lg_t(N,E_l)g_t(∇_{E_i}E_k,E_l)`. -/
theorem component_slope (F : SliceFrame X.datum.slab) (hx : x.1 ∈ Icc 0 S) (θ : Sphere)
    (i k : Fin 3) : spaceD (fun y => X.datum.slab.slice y (X.N y θ) (F.E k y)) x (F.E i x) =
      X.normalEntry F i k x θ + ∑ l, X.datum.slab.slice x (X.N x θ) (F.E l x) *
        frameEntry F i k l x := by
  rw [X.pair_slope hx (X.normal_smooth.at_angle θ) (X.frame_contDiff F k)]
  refine congrArg (_ + ·) ?_
  conv_lhs => rw [F.expand hx (covE X.datum.slab x (F.E k) ((0:ℝ),F.E i x))]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem frameEntry_smooth (F : SliceFrame X.datum.slab) (i k l : Fin 3) :
    ContDiffOn ℝ ∞ (frameEntry F i k l) (closedSlab S) :=
  X.coefficient_smooth (X.frame_contDiff F k) (X.frame_contDiff F i) (X.frame_contDiff F l)

theorem normalEntry_smooth (F : SliceFrame X.datum.slab) (i k : Fin 3) :
    SmoothAmp S (X.normalEntry F i k) := by
  have h1 := ((X.component_smooth F k).spaceD X.datum.pos).apply (.of_space (X.frame_contDiff F i))
  have h2 : SmoothAmp S fun x θ => ∑ l, X.datum.slab.slice x (X.N x θ) (F.E l x) *
      frameEntry F i k l x :=
    .sum fun l _ => (X.component_smooth F l).mul (.of_space (X.frameEntry_smooth F i k l))
  refine (h1.add h2.neg).congr fun x hx θ => ?_
  rw [X.component_slope F hx θ i k]
  exact (add_neg_cancel_right _ _).symm

/-- A bound for `|∇N|` on the faces controls its entries. -/
theorem normalEntry_own (F : SliceFrame X.datum.slab) {L : ℝ} (hL : 0 ≤ L)
    (hN : X.ownNorm (fun x θ => ‖Optical.PhaseSlab.size X.datum.slab x
      (two (X.normalGrad x θ))‖ₑ) ≤ ENNReal.ofReal L) (i k : Fin 3) :
    X.Own (X.normalEntry F i k) L := by
  refine .of_le (X.normalEntry_smooth F i k) hL hN fun x hx θ => sq_le_sq.mp ?_
  rw [X.normalGrad_frame F hx]
  have h1 := Finset.single_le_sum (f := fun k => X.normalEntry F i k x θ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 := Finset.single_le_sum (f := fun i => ∑ k, X.normalEntry F i k x θ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- The scalar `div_{g_t}(zN)` at a fixed angle. -/
def divN (z : ℝ × Space → Sphere → ℝ) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  sliceDiv X.datum.slab (fun y => z y θ • X.N y θ) x

/-- `div(zN) = ∑_kg_t(N,E_k)E_kz + z∑_kg_t(∇_{E_k}N,E_k)`. -/
theorem divN_frame (F : SliceFrame X.datum.slab) (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S)
    (θ : Sphere) : X.divN z x θ =
      ∑ k, X.datum.slab.slice x (X.N x θ) (F.E k x) * spaceD (fun y => z y θ) x (F.E k x) +
        z x θ * ∑ k, X.normalEntry F k k x θ := by
  have hz' : ContDiff ℝ 1 fun y => z (x.1,y) θ := (hz.slice hx θ).of_le (by simp)
  have hN' : ContDiff ℝ 1 fun y => X.N (x.1,y) θ := (X.normal_smooth.slice hx θ).of_le (by simp)
  have h1 := X.sliceDiv_smul hx (f := fun y => z y θ) (V := fun y => X.N y θ) hz'.contDiffAt
    hN'.contDiffAt
  rw [divN,h1,X.sliceDiv_frame hx F (X.normal_smooth.at_angle θ)]
  refine congrArg (· + _) ?_
  conv_lhs => rw [F.expand hx (X.N x θ)]
  simp only [map_sum,map_smul,smul_eq_mul]

/-- `div(zN) = ρ⁻¹∑_i∂_i(ρzN^i)`. -/
theorem divN_density (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    X.divN z x θ = (X.rho x)⁻¹ *
      ∑ i, spaceD (fun y => X.rho y * (z y θ * X.N y θ i)) x (unitVec i) := by
  have h : ContDiff ℝ 1 fun y => z (x.1,y) θ • X.N (x.1,y) θ :=
    ((hz.slice hx θ).smul (X.normal_smooth.slice hx θ)).of_le (by simp)
  exact X.sliceDiv_density hx (V := fun y => z y θ • X.N y θ) h.contDiffAt

theorem divN_smooth (hz : SmoothAmp S z) : SmoothAmp S (X.divN z) := by
  have hr : SmoothAmp S fun x _ => X.rho x := .of_space X.rho_smooth
  have h1 : SmoothAmp S fun x θ =>
      ∑ i, spaceD (fun y => X.rho y * (z y θ * X.N y θ i)) x (unitVec i) := .sum fun i _ =>
    (hr.mul (hz.mul (X.normal_smooth.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))).direction
      X.datum.pos (unitVec i)
  exact ((hr.inv fun x hx _ => (X.rho_pos hx).ne').mul h1).congr fun x hx θ =>
    X.divN_density hz hx θ

/-- `div(zN)` has own norm at most `3(1+L)M` when `z` has size `M` and `∇N` has own norm `L`. -/
theorem divN_own (F : SliceFrame X.datum.slab) {L : ℝ} (hL : 0 ≤ L)
    (hN : X.ownNorm (fun x θ => ‖Optical.PhaseSlab.size X.datum.slab x
      (two (X.normalGrad x θ))‖ₑ) ≤ ENNReal.ofReal L) (hz : X.Slopes F z M) :
    X.Own (X.divN z) (3 * (1 + L) * M) := by
  have h1 := Own.sum Finset.univ fun k _ =>
    (hz.own k).mul (X.component_smooth F k) zero_le_one fun x hx θ => X.component_le F hx θ k
  have h2 := (Own.sum Finset.univ fun k _ => X.normalEntry_own F hL hN k k).mul
    hz.smooth hz.nonneg hz.le
  refine ((h1.add h2).congr fun x hx θ => X.divN_frame F hz.smooth hx θ).mono (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end SignedPrefix

end Curvature.Aggregation
