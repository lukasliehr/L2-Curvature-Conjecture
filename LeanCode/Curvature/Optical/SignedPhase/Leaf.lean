import Curvature.Angular.CrossMap.Jacobian
import Curvature.Optical.SignedPhase.Charts

/-!
# Charts of the slices of a signed optical family

Theorem `st:short-null:fixed:charts`, first part. The inverse `Φ_{t,ω}` of the optical map pulls the
metric of the slice back to a metric which is comparable with the product Euclidean metric, with
the constant `9K⁶`. In coordinates `(v,y)` it is a leaf chart of the phase.
-/

open Set Module Manifold IsManifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedPhase

open Angular (Sphere planeAt)
open Dispersive (Target targetBasis)
open Heat.Plane (X)

/-- An orthonormal basis of the angular plane. -/
theorem exists_basis (θ : Sphere) : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :=
  ⟨(stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))⟩

/-- The coordinates `(v,y)` of the target of the optical map. -/
def targetCoords {θ : Sphere} (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    (ℝ × X) ≃L[ℝ] Target θ :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e.repr.symm.toContinuousLinearEquiv).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (planeAt θ)).symm

theorem targetCoords_apply {θ : Sphere} (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : ℝ × X) :
    targetCoords e z = WithLp.toLp 2 (z.1,e.repr.symm z.2) := rfl

theorem targetCoords_norm {θ : Sphere} (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : ℝ × X) :
    ‖targetCoords e z‖^2 = z.1^2 + ‖z.2‖^2 := by
  rw [targetCoords_apply,WithLp.prod_norm_sq_eq_of_L2]
  change ‖z.1‖^2 + ‖e.repr.symm z.2‖^2 = _
  rw [LinearIsometryEquiv.norm_map,Real.norm_eq_abs,sq_abs]

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace V N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {σ : ℝ}
    {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}
    (h : FixedPhase (V := V) I g J t P j o F σ u t₀ t₁ K)

local notation "S" => 𝓘(ℝ,V)
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

include h

/-- The metric bound for the inverse `Φ_{t,ω}` of the optical map. -/
theorem inverse_comparison [FiniteDimensional ℝ V] (r : J) (θ : Sphere)
    {f : P r ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ} (hf : ⇑f = opticalMap j u r θ)
    (y w : Target θ) :
    let x : TangentSpace S (f.symm y) := mfderiv 𝓘(ℝ,Target θ) S f.symm y w
    (9*K^6)⁻¹ * ‖w‖^2 ≤ inducedField S I (j r) g (f.symm y) x x ∧
      inducedField S I (j r) g (f.symm y) x x ≤ 9*K^6 * ‖w‖^2 := by
  intro x
  obtain ⟨e⟩ := exists_basis θ
  have hfs : MDifferentiableAt 𝓘(ℝ,Target θ) S f.symm y := f.symm.mdifferentiable (by simp) y
  have hj : MDifferentiableAt S I (j r) (f.symm y) := (h.slab.smooth r).mdifferentiable (by simp) _
  have hc := h.comparison θ e (h.slab.dt_slice r (f.symm y) x)
  have hd (i : Fin 3) : mvfderiv I (opticalCoordinate u θ e i) (j r (f.symm y))
      (mfderiv S I (j r) (f.symm y) x) = (targetBasis e).repr w i := by
    have hφ : MDifferentiableAt I 𝓘(ℝ,ℝ) (opticalCoordinate u θ e i) (j r (f.symm y)) :=
      (h.smooth_coordinate θ e i).mdifferentiable _
    let q : Target θ →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((targetBasis e).repr.toContinuousLinearEquiv : Target θ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    have he : opticalCoordinate u θ e i ∘ j r ∘ f.symm = q := funext fun y => by
      change opticalCoordinate u θ e i (j r (f.symm y)) = (targetBasis e).repr y i
      rw [← opticalMap_repr,← hf,f.apply_symm_apply]
    have h₁ := mfderiv_comp y hφ (hj.comp y hfs)
    rw [he,mfderiv_comp y hj hfs,mfderiv_eq_fderiv,q.fderiv] at h₁
    exact (DFunLike.congr_fun h₁ w).symm
  have hy : ∑ i, mvfderiv I (opticalCoordinate u θ e i) (j r (f.symm y))
      (mfderiv S I (j r) (f.symm y) x)^2 = ‖w‖^2 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [hd i],← EuclideanSpace.real_norm_sq_eq,
      LinearIsometryEquiv.norm_map]
  rw [hy] at hc
  rw [inducedField_apply]
  exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans_le h.one_le_const)).mpr hc.1,hc.2⟩

/-- Theorem `st:short-null:fixed:charts`, the slices. The inverse of the optical map in the
coordinates `(v,y)` is a leaf chart of the phase with constant `9K⁶`. -/
def leafChart [FiniteDimensional ℝ V] [∀ r, IsManifold S ∞ (P r)] (r : J) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    ShortNull.LeafChart S (inducedField S I (j r) g) (fun z => u (j r z,θ)) (9*K^6) where
  riemannian := h.slab.slice_metric r
  one_le := h.one_le_const
  map := (targetCoords e).toDiffeomorph.trans (Classical.choose (h.charts r θ)).symm
  level z := by
    let f := Classical.choose (h.charts r θ)
    have hf : ⇑f = opticalMap j u r θ := Classical.choose_spec (h.charts r θ)
    have he : opticalMap j u r θ (f.symm (targetCoords e z)) = targetCoords e z := by
      rw [← hf,f.apply_symm_apply]
    exact congrArg (fun y : Target θ => y.fst) he
  bounds z w := by
    let f := Classical.choose (h.charts r θ)
    have hf : ⇑f = opticalMap j u r θ := Classical.choose_spec (h.charts r θ)
    have hc := h.inverse_comparison r θ hf (targetCoords e z) (targetCoords e w)
    rw [targetCoords_norm] at hc
    have hd : mfderiv 𝓒 S ((targetCoords e).toDiffeomorph.trans f.symm) z w =
        mfderiv 𝓘(ℝ,Target θ) S f.symm (targetCoords e z) (targetCoords e w) := by
      have h₁ := mfderiv_comp z (I := 𝓒) (I' := 𝓘(ℝ,Target θ)) (I'' := S) (f := targetCoords e)
        (g := f.symm) (f.symm.mdifferentiable (by simp) _)
        (targetCoords e).differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv (f := targetCoords e),(targetCoords e).fderiv] at h₁
      exact DFunLike.congr_fun h₁ w
    rw [hd]
    exact hc

/-- The leaf chart restricted to a level of the phase is the transported chart at that time. -/
theorem leafChart_eq [FiniteDimensional ℝ V] [∀ r, IsManifold S ∞ (P r)] (r : J) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (v : ℝ) (y : X) :
    j r ((h.leafChart r θ e).map (v,y)) = h.chart θ e v (r,y) :=
  (h.chart_eq θ e v r y (Classical.choose_spec (h.charts r θ))).symm

end Curvature.Optical.FixedPhase
