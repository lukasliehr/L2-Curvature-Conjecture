import Curvature.Optical.Alignment.Cap
import Curvature.Strategy.Provisional.Transition

/-!
# The transported graph and the translated cutoffs

Lemma `st:fd115-3:face`. The label map `Φ_t = (v_σ,d_ωv_σ)(t,·,ω)` is constant along the rays, so
the chart of the face is `Φ_t⁻¹ ∘ Φ_0 ∘ X_0`. Its velocity `nN` has Euclidean length at most `√Λ`,
and the time length is at most one. This is the displacement allowed by the translated cutoff
theorem. On a single slice the rays are constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-- The core, nesting and support properties of the four graph cutoffs on the rays `X` over `[0,S]`,
their bounds in `W^{2,∞}(dy)`, and the area of their supports for `dy` and `J_t dy`. -/
structure GraphCutoffs (K Λ S : ℝ) (X : ℝ → R₂ → Space) (J : ℝ → R₂ → ℝ) (x₀ : Space)
    (ϑ : ℕ → R₂ → ℝ) : Prop where
  smooth : ∀ m, ContDiff ℝ ∞ (ϑ m)
  compact : ∀ m, HasCompactSupport (ϑ m)
  range : ∀ m y, ϑ m y ∈ Icc (0:ℝ) 1
  core : ∀ m, ∀ t ∈ Icc 0 S, ∀ y, ‖X t y - x₀‖ ≤ radius K Λ m → ϑ m y = 1
  support : ∀ m, ∀ y ∈ tsupport (ϑ m), ∀ t ∈ Icc 0 S, ‖X t y - x₀‖ ≤ radius K Λ (m+1) - 1
  nested : ∀ m, ∀ y ∈ tsupport (ϑ m), ϑ (m+1) y = 1
  derivatives : ∀ m ≤ 3, ∀ y, |ϑ m y| + ‖fderiv ℝ (ϑ m) y‖ + ‖fderiv ℝ (fderiv ℝ (ϑ m)) y‖ ≤
    graphConstant K Λ
  area : ∀ m ≤ 3, volume (tsupport (ϑ m)) ≤ ENNReal.ofReal (graphConstant K Λ)
  face_area : ∀ m ≤ 3, ∀ t ∈ Icc 0 S, (volume.withDensity fun y => ENNReal.ofReal (J t y))
    (tsupport (ϑ m)) ≤ ENNReal.ofReal (graphConstant K Λ)

/-- The core and support of the ambient cutoff, with the bounds of its metric gradient and of the
volume of its support for the metrics `g_t` over `[0,S]`. -/
structure AmbientCutoff (K Λ S : ℝ) (g : ℝ → BilinearField (𝓡 3) Space) (x₀ : Space)
    (ϑ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϑ
  compact : HasCompactSupport ϑ
  range : ∀ x, ϑ x ∈ Icc (0:ℝ) 1
  core : ∀ x, ‖x - x₀‖ ≤ radius K Λ 4 → ϑ x = 1
  support : ∀ x ∈ tsupport ϑ, ‖x - x₀‖ ≤ 2 * radius K Λ 4
  gradient : ∀ t ∈ Icc 0 S, ∀ x, CoordinateDensity.differentialLength (g t) ϑ x ≤
    4 * √Λ * firstSup / radius K Λ 4
  volume : ∀ t ∈ Icc 0 S, ∃ hg : IsRiemannian (𝓡 3) (g t),
    hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) (tsupport ϑ) ≤
      ENNReal.ofReal (32 * Real.pi / 3 * Λ ^ (3 / 2 : ℝ) * radius K Λ 4 ^ 3)

theorem exists_graphCutoffs {θ : Sphere} (e : R₂ ≃ₗᵢ[ℝ] planeAt θ) {f : R₂ → ℝ} (hK : 1 ≤ K)
    (hf : Differentiable ℝ f) (hd : ∀ y, ‖fderiv ℝ f y‖ ≤ K) {X : ℝ → R₂ → Space}
    {J : ℝ → R₂ → ℝ} (h₀ : ∀ y, X 0 y = (e y).val + f y • θ.val)
    (hX : ∀ t ∈ Icc 0 S, ∀ y, ‖X t y - X 0 y‖ ≤ √Λ) (hJ : ∀ t ∈ Icc 0 S, ∀ y, J t y ≤ K)
    (x₀ : Space) : GraphCutoffs K Λ S X J x₀ (graphCutoff e f x₀ K Λ) := by
  have h (m : ℕ) := graph_cutoffs (e := e) hK hf hd h₀ hX x₀ m
  have hu {m : ℕ} (hm : m ≤ 3) := graph_uniform (e := e) (f := f) (x₀ := x₀) (Λ := Λ) hK hm
  exact ⟨fun m => (h m).1,fun m => (h m).2.1,fun m => (h m).2.2.1,fun m => (h m).2.2.2.1,
    fun m y hy => ((h m).2.2.2.2.1 y hy).1,fun m y hy => ((h m).2.2.2.2.1 y hy).2,
    fun m hm => (hu hm).1,fun m hm => (hu hm).2.1,fun m hm t ht => (hu hm).2.2 _ (hJ t ht)⟩

theorem exists_ambientCutoff {g : ℝ → BilinearField (𝓡 3) Space} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
    (hg : ∀ t ∈ Icc 0 S, IsRiemannian (𝓡 3) (g t))
    (hc : ∀ t ∈ Icc 0 S, CoordinateDensity.Comparable (d := 3) (g t) Λ) (x₀ : Space) :
    AmbientCutoff K Λ S g x₀ (ambientCutoff x₀ K Λ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ambient_cutoff (Λ := Λ) hK hΛ x₀
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun t ht => (h₆ (g t) (hg t ht) (hc t ht)).1,
    fun t ht => ⟨hg t ht,(h₆ (g t) (hg t ht) (hc t ht)).2⟩⟩

/-- A point is the sum of its projection to `ω^⊥`, in orthonormal coordinates, and its height. -/
theorem plane_split {θ : Sphere} (a : AngularBasis θ) (x : Space) :
    x = (a.repr.symm (planeCoordinates a x)).val + ⟪θ.val,x⟫ • θ.val := by
  have hθ : ⟪θ.val,θ.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have hz : x - ⟪θ.val,x⟫ • θ.val ∈ planeAt θ := by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      inner_smul_right,hθ,mul_one,sub_self]
  have h : planeCoordinates a x = a.repr ⟨_,hz⟩ := by
    refine PiLp.ext fun i => ?_
    rw [a.repr_apply_apply]
    change ⟪(a i : Space),x⟫ = ⟪(a i : Space),x - ⟪θ.val,x⟫ • θ.val⟫
    rw [inner_sub_right,inner_smul_right,adaptedAxes_normal,mul_zero,sub_zero]
  rw [h,LinearIsometryEquiv.symm_apply_apply]
  exact (sub_add_cancel x _).symm

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem X_zero (y : R₂) : D.X σ θ c 0 y =
    ((D.labels.plane σ θ).repr.symm y).val + D.height σ θ c y • θ.val := by
  have hy : planeCoordinates (D.labels.plane σ θ) (D.X σ θ c 0 y) = y :=
    congrArg Prod.snd (D.labels.graph_zero σ θ (c,y))
  have h := plane_split (D.labels.plane σ θ) (D.X σ θ c 0 y)
  rwa [hy] at h

theorem height_smooth : ContDiff ℝ ∞ (D.height σ θ c) :=
  contDiff_const.inner ℝ ((D.labels.graph σ θ 0).contDiff.comp (contDiff_const.prodMk contDiff_id))

theorem displacement {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    ‖D.X σ θ c t y - D.X σ θ c 0 y‖ ≤ √Λ := by
  have h := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (D.chart σ θ).velocity (c,y) s hs)
    (fun s hs => D.uniform.velocity_le σ θ hs _) (zero_time D.T) ht
  refine h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
  rw [sub_zero,Real.norm_of_nonneg ht.1]
  exact ht.2.trans D.time

/-- The area density of the labels is the density of the planar setting. -/
theorem density_eq {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    (D.chart σ θ).density (t,(c,y)) = ((D.planar σ θ c).A.P t).ρ y := by
  have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
    EuclideanSpace.basisFun_apply _ _ _
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => √M.det) (Matrix.ext fun i j => ?_)
  refine Eq.trans ?_ ((D.planar σ θ c).metric t ht y (Sobolev.axis i) (Sobolev.axis j)).symm
  change (D.chart σ θ).metric (t,(c,y)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i)
    (0,EuclideanSpace.basisFun (Fin 2) ℝ j) = _
  rw [hb,hb]

/-- **Lemma** `st:fd115-3:face` for `0 < S ≤ 1`: the transported chart, its velocity and image, and
the cutoffs at every center. The constants depend only on `K`, `Λ` and the cutoff profile. -/
theorem transported_face :
    (∀ y, D.X σ θ c 0 y = ((D.labels.plane σ θ).repr.symm y).val + D.height σ θ c y • θ.val) ∧
    (∀ t ∈ Icc 0 S, ∀ y, D.X σ θ c t y =
      D.labels.angular σ θ t ((D.labels.angular σ θ 0).symm (D.X σ θ c 0 y))) ∧
    (∀ t ∈ Icc 0 S, Function.Injective (D.X σ θ c t) ∧
      Set.range (D.X σ θ c t) = {x | D.T.v σ (t,x) θ = c}) ∧
    (∀ t ∈ Icc 0 S, ∀ y, HasDerivWithinAt (fun s => D.X σ θ c s y)
      (D.n (t,D.X σ θ c t y) • D.T.V σ (t,D.X σ θ c t y) θ) (Icc 0 S) t) ∧
    (∀ t ∈ Icc 0 S, ∀ y, ‖D.X σ θ c t y - D.X σ θ c 0 y‖ ≤ √Λ) ∧
    (∀ t ∈ Icc 0 S, faceArea D.T σ θ c t = (volume.withDensity fun y =>
      ENNReal.ofReal ((D.chart σ θ).density (t,(c,y)))).map (D.X σ θ c t)) ∧
    ∀ x₀ : Space, GraphCutoffs K Λ S (D.X σ θ c) (fun t y => (D.chart σ θ).density (t,(c,y))) x₀
        (D.cutoff σ θ c x₀) ∧
      AmbientCutoff K Λ S (fun t x => D.T.slab.slice (t,x)) x₀ (D.ambient x₀) := by
  refine ⟨D.X_zero σ θ c,fun t ht y => (D.labels.angular_transition σ θ ht (c,y)).symm,
    fun t ht => ⟨fun y z h => congrArg Prod.snd ((D.labels.graph σ θ t).injective h),?_⟩,
    fun t ht y => (D.chart σ θ).velocity (c,y) t ht,fun t ht => D.displacement σ θ c ht,
    fun t ht => (D.chart σ θ).section_area ht c,fun x₀ => ⟨?_,?_⟩⟩
  · refine Subset.antisymm (range_subset_iff.mpr fun y => (D.chart σ θ).level t ht (c,y))
      fun x hx => ?_
    have h₁ := ((D.chart σ θ).inverse_fst ht x).trans hx
    refine ⟨((D.labels.graph σ θ t).symm x).2,?_⟩
    have h₂ : (c,((D.labels.graph σ θ t).symm x).2) = (D.labels.graph σ θ t).symm x :=
      Prod.ext h₁.symm rfl
    exact (congrArg (D.labels.graph σ θ t) h₂).trans ((D.labels.graph σ θ t).apply_symm_apply x)
  · exact exists_graphCutoffs _ D.one ((D.height_smooth σ θ c).differentiable (by simp))
      (D.slope σ θ c) (D.X_zero σ θ c) (fun t ht => D.displacement σ θ c ht)
      (fun t ht y => (D.density_eq σ θ c ht y).le.trans (((D.planar σ θ c).A.P t).density y).2) x₀
  · exact exists_ambientCutoff D.one D.one_ratio (fun t ht => D.T.slab.riemannian t ht)
      (fun t ht x v => D.uniform.comparison t ht x v) x₀

end SlabData

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem X_zero (y : R₂) : D.graph σ θ (c,y) =
    ((D.plane σ θ).repr.symm y).val + D.height σ θ c y • θ.val := by
  have hy : planeCoordinates (D.plane σ θ) (D.graph σ θ (c,y)) = y := by
    have h := D.graph_symm σ θ (D.graph σ θ (c,y))
    rw [Diffeomorph.symm_apply_apply] at h
    exact (congrArg Prod.snd h).symm
  have h := plane_split (D.plane σ θ) (D.graph σ θ (c,y))
  rwa [hy] at h

theorem height_smooth : ContDiff ℝ ∞ (D.height σ θ c) :=
  contDiff_const.inner ℝ ((D.graph σ θ).contDiff.comp (contDiff_const.prodMk contDiff_id))

/-- **Lemma** `st:fd115-3:face` for `S = 0`: the graph parametrizes the whole section, and the
cutoffs for the constant rays have the same properties on the single slice. -/
theorem initial_face :
    (∀ y, D.graph σ θ (c,y) =
      ((D.plane σ θ).repr.symm y).val + D.height σ θ c y • θ.val) ∧
    Function.Injective (fun y => D.graph σ θ (c,y)) ∧
    Set.range (fun y => D.graph σ θ (c,y)) = {x | D.v σ (x,θ) = c} ∧
    ∀ x₀ : Space, GraphCutoffs K Λ 0 (fun _ y => D.graph σ θ (c,y))
        (fun _ => (D.leaf σ θ c).P.ρ) x₀ (D.cutoff σ θ c x₀) ∧
      AmbientCutoff K Λ 0 (fun _ => D.g) x₀ (D.ambient x₀) := by
  have hl (x : Space) : ((D.graph σ θ).symm x).1 = D.v σ (x,θ) :=
    congrArg Prod.fst (D.graph_symm σ θ x)
  refine ⟨D.X_zero σ θ c,fun y z h => congrArg Prod.snd ((D.graph σ θ).injective h),
    Subset.antisymm (range_subset_iff.mpr fun y => ?_) fun x hx => ?_,fun x₀ => ⟨?_,?_⟩⟩
  · change D.v σ (D.graph σ θ (c,y),θ) = c
    rw [← hl,Diffeomorph.symm_apply_apply]
  · have h₂ : (c,((D.graph σ θ).symm x).2) = (D.graph σ θ).symm x :=
      Prod.ext ((hl x).trans hx).symm rfl
    exact ⟨_,(congrArg (D.graph σ θ) h₂).trans ((D.graph σ θ).apply_symm_apply x)⟩
  · exact exists_graphCutoffs _ D.one ((D.height_smooth σ θ c).differentiable (by simp))
      (D.slope σ θ c) (D.X_zero σ θ c) (fun _ _ y => by simp)
      (fun _ _ y => ((D.leaf σ θ c).P.density y).2) x₀
  · exact exists_ambientCutoff D.one D.one_ratio (fun _ _ => D.riemannian)
      (fun _ _ x v => D.compared x v) x₀

end CapData
end Curvature.Optical.Alignment
