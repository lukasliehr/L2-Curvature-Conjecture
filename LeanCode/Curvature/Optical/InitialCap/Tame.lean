import Curvature.Optical.InitialCap.Half

/-!
# Uniform families with half-order first derivative

For `st:fd096-3:frame` and `st:fd096-3:expansion`. Smooth functions of a
bounded array whose gradient is in the half-order class have the same
property on compact subsets of the domain. Evaluation of operator arrays
is the bilinear product with one coefficient factor.
-/

open Filter MeasureTheory Set Module Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)

variable {ι : Type*} {η : ι → ℝ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Coef.apply {T : ι → X → E →L[ℝ] F} {a : ι → X → E} (hT : Coef T) (ha : Coef a) :
    Coef (fun i y => T i y (a i y)) :=
  Coef.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT ha

theorem Coef.comp_all [FiniteDimensional ℝ E] {Φ : E → F} (hΦ : ContDiff ℝ ∞ Φ)
    {a : ι → X → E} (h : Coef a) : Coef (fun i y => Φ (a i y)) :=
  h.comp_closed isClosed_univ isOpen_univ subset_rfl hΦ.contDiffOn fun _ _ => mem_univ _

namespace Half

theorem apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {T : ι → X → E →L[ℝ] F}
    {a : ι → X → E} (hT : Coef T) (ha : Half η a) : Half η (fun i y => T i y (a i y)) :=
  bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT ha

theorem apply' [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {T : ι → X → E →L[ℝ] F}
    {a : ι → X → E} (hT : Half η T) (ha : Coef a) : Half η (fun i y => T i y (a i y)) :=
  bilin' (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT ha

theorem const_apply {T : ι → X → E →L[ℝ] F} (hT : Half η T) (v : E) :
    Half η (fun i y => T i y v) := hT.clm (ContinuousLinearMap.apply ℝ F v)

end Half

/-- A coefficient family with gradient in the half-order class. -/
structure Tame (η : ι → ℝ) (a : ι → X → E) : Prop where
  coef : Coef a
  slope : Half η (fun i y => fderiv ℝ (a i) y)

namespace Tame
variable {a : ι → X → E} {b : ι → X → F}

theorem clm (h : Tame η a) (L : E →L[ℝ] F) : Tame η (fun i y => L (a i y)) := by
  refine ⟨h.coef.clm L,?_⟩
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_))
    (h.slope.clm (ContinuousLinearMap.compL ℝ X E F L))
  exact (L.hasFDerivAt.comp y
    ((h.coef.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv.symm

theorem prodMk (h : Tame η a) (k : Tame η b) : Tame η (fun i y => (a i y,b i y)) := by
  refine ⟨h.coef.prodMk k.coef,?_⟩
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_))
    ((h.slope.clm (ContinuousLinearMap.compL ℝ X E (E × F) (.inl ℝ E F))).add
      (k.slope.clm (ContinuousLinearMap.compL ℝ X F (E × F) (.inr ℝ E F))))
  rw [(((h.coef.smooth i).differentiable (by simp) y).hasFDerivAt.prodMk
    ((k.coef.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv]
  ext v <;> simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem comp {Φ : E → F} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (h : Tame η a) (hm : ∀ i y, a i y ∈ K) :
    Tame η (fun i y => Φ (a i y)) := by
  refine ⟨h.coef.comp hK hU hs hΦ hm,?_⟩
  have hd := h.coef.comp hK hU hs (hΦ.fderiv_of_isOpen hU (m := ∞) (by simp)) hm
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_))
    (Half.bilin (ContinuousLinearMap.compL ℝ X E F) hd h.slope)
  exact (((hΦ.contDiffAt (hU.mem_nhds (hs (hm i y)))).differentiableAt
    (by simp)).hasFDerivAt.comp y
      ((h.coef.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv.symm

theorem comp_closed {Φ : E → F} {K U : Set E} (hK : IsClosed K) (hU : IsOpen U) (hs : K ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (h : Tame η a) (hm : ∀ i y, a i y ∈ K) :
    Tame η (fun i y => Φ (a i y)) := by
  obtain ⟨L,_,hb⟩ := h.coef.bound
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  exact h.comp ((isCompact_closedBall (0:E) L).inter_right hK) hU (inter_subset_right.trans hs) hΦ
    fun i y => ⟨mem_closedBall_zero_iff.mpr ((hb i).1 y),hm i y⟩

theorem comp_all {Φ : E → F} (hΦ : ContDiff ℝ ∞ Φ) (h : Tame η a) :
    Tame η (fun i y => Φ (a i y)) :=
  h.comp_closed isClosed_univ isOpen_univ subset_rfl hΦ.contDiffOn fun _ _ => mem_univ _

theorem bilin [FiniteDimensional ℝ G] (B : E →L[ℝ] F →L[ℝ] G) (h : Tame η a) (k : Tame η b) :
    Tame η (fun i y => B (a i y) (b i y)) :=
  (h.prodMk k).comp_all (Φ := fun z => B z.1 z.2) B.isBoundedBilinearMap.contDiff

theorem of_half (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∃ K : ℝ, ∀ i y, ‖a i y‖ ≤ K)
    (hη : ∀ i, 0 ≤ η i) (hη' : ∃ T : ℝ, ∀ i, η i ≤ T)
    (h : Half η (fun i y => fderiv ℝ (a i) y)) : Tame η a :=
  ⟨Coef.of_derivative ha hb hη hη' h,h⟩

end Tame
end Curvature.Optical.InitialCap
