import Curvature.Fourier.HyperplaneTrace.Slices
import Curvature.Measure.CoordinateDensity
import Curvature.Optical.ShortNull.Surface.Basic

/-!
# Leaf charts

Definition `st:short-null:setting` (4). A leaf chart is a global diffeomorphism `ℝ × ℝ² → Σ`
whose first coordinate is the scalar w, with the pulled back metric comparable to the Euclidean
metric in dimension three. Its restriction to a level of w is a surface chart with the same
constant, by restriction of the quadratic form bound to `{0} × ℝ²`.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "𝓟" => 𝓘(ℝ,X)

/-- A leaf chart of constant `C` for the scalar `w` on a Riemannian three-manifold. The square
of the Euclidean length on `ℝ × ℝ²` is written as `v² + |y|²`. -/
structure LeafChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (g : BilinearField I N) (w : N → ℝ) (C : ℝ) where
  riemannian : IsRiemannian I g
  one_le : 1 ≤ C
  map : Diffeomorph 𝓒 I (ℝ × X) N ∞
  level : ∀ z : ℝ × X, w (map z) = z.1
  bounds : ∀ z u : ℝ × X,
    C⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ g (map z) (mfderiv 𝓒 I map z u) (mfderiv 𝓒 I map z u) ∧
      g (map z) (mfderiv 𝓒 I map z u) (mfderiv 𝓒 I map z u) ≤ C * (u.1^2 + ‖u.2‖^2)

/-- The Euclidean length in the coordinates `(v,y)`. -/
theorem prepend_norm (u : ℝ × X) : ‖prependTime 2 u‖^2 = u.1^2 + ‖u.2‖^2 := by
  obtain ⟨a,y⟩ := u
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.sum_univ_one,prependTime_first]
  · rw [Fourier.HyperplaneTrace.prepend_space]

namespace LeafChart

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ N] {g : BilinearField I N} {w : N → ℝ}
    {C : ℝ} (Φ : LeafChart I g w C) (v : ℝ)

include Φ in
/-- The scalar of a leaf chart is smooth. -/
theorem smooth_scalar : ContMDiff I 𝓘(ℝ,ℝ) ∞ w := by
  have h : w = Prod.fst ∘ Φ.map.symm := funext fun p => by
    have := Φ.level (Φ.map.symm p)
    rwa [Φ.map.apply_symm_apply] at this
  rw [h]
  exact contDiff_fst.contMDiff.comp Φ.map.symm.contMDiff

/-- The level set `w⁻¹(v)` is the image of `{v} × ℝ²`. -/
theorem range_level : range (fun y : X => Φ.map (v,y)) = w ⁻¹' {v} := by
  ext p
  constructor
  · rintro ⟨y,rfl⟩
    exact Φ.level _
  · intro hp
    refine ⟨(Φ.map.symm p).2,?_⟩
    have h : (Φ.map.symm p).1 = v := by
      rw [← Φ.level,Φ.map.apply_symm_apply]
      exact hp
    change Φ.map (v,(Φ.map.symm p).2) = p
    rw [← h,Prod.mk.eta,Φ.map.apply_symm_apply]

theorem level_deriv (y u : X) : mfderiv 𝓟 I (fun y : X => Φ.map (v,y)) y u =
    mfderiv 𝓒 I Φ.map (v,y) ((0,u) : ℝ × X) := by
  have hd : HasFDerivAt (fun y : X => (v,y)) (ContinuousLinearMap.inr ℝ ℝ X) y :=
    (hasFDerivAt_const (𝕜 := ℝ) v y).prodMk (hasFDerivAt_id _)
  have hc := mfderiv_comp y (Φ.map.mdifferentiable (by simp) (v,y))
    hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv (f := fun y : X => (v,y)),hd.fderiv] at hc
  exact DFunLike.congr_fun hc u

/-- The restriction `Φ(v,·)` is a surface chart of `w⁻¹(v)`. -/
def chart : SurfaceChart I g (w ⁻¹' {v}) C where
  map y := Φ.map (v,y)
  metric := Φ.riemannian.toSmoothMetric
  one_le := Φ.one_le
  smooth := Φ.map.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff
  embedding := Φ.map.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight v)
  range_eq := Φ.range_level v
  bounds y u := by
    rw [Φ.level_deriv]
    have h := Φ.bounds (v,y) (0,u)
    simpa only [zero_pow two_ne_zero,zero_add] using h

theorem chart_map (y : X) : (Φ.chart v).map y = Φ.map (v,y) := rfl

section Cartesian

variable {H₃ : Type*} [TopologicalSpace H₃] [ChartedSpace H₃ N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H₃} [IsManifold J ∞ N]
    {h : BilinearField J N} (Θ : LeafChart J h w C)

/-- The same chart on the three-dimensional Euclidean space, with v as first coordinate. -/
def cartesian : Diffeomorph (𝓡 3) J (EuclideanSpace ℝ (Fin 3)) N ∞ :=
  (prependTime 2).symm.toDiffeomorph.trans Θ.map

theorem cartesian_apply (z : ℝ × X) : Θ.cartesian (prependTime 2 z) = Θ.map z :=
  congrArg Θ.map ((prependTime 2).symm_apply_apply z)

theorem cartesian_deriv (x u : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) J Θ.cartesian x u =
      mfderiv 𝓒 J Θ.map ((prependTime 2).symm x) ((prependTime 2).symm u) := by
  have hc := mfderiv_comp x (Θ.map.mdifferentiable (by simp) ((prependTime 2).symm x))
    ((prependTime 2).symm.differentiableAt.mdifferentiableAt (x := x))
  rw [mfderiv_eq_fderiv (f := (prependTime 2).symm),(prependTime 2).symm.fderiv] at hc
  exact DFunLike.congr_fun hc u

/-- The bound `C⁻¹ δ₃ ≤ Φ*g ≤ C δ₃` in Cartesian coordinates. -/
theorem comparable : CoordinateDensity.Comparable
    (CoordinateDensity.pullback h Θ.cartesian) C := fun x u => by
  rw [CoordinateDensity.pullback_apply,Θ.cartesian_deriv]
  have hb := Θ.bounds ((prependTime 2).symm x) ((prependTime 2).symm u)
  have hn : ‖u‖^2 = ((prependTime 2).symm u).1^2 + ‖((prependTime 2).symm u).2‖^2 := by
    rw [← prepend_norm,ContinuousLinearEquiv.apply_symm_apply]
  rw [hn]
  exact hb

end Cartesian
end LeafChart
end Curvature.Optical.ShortNull
