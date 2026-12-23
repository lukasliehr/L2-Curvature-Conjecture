import Curvature.Optical.SignedFaces.Hessian
import Curvature.Optical.ShortNull.Traces.Fixed

/-!
# The connection array on the sections

The first step of `st:strichartz-energy-bridge:fixed-optical:traces`. The `27` coefficients
`Γ = (g(∇_{e_i}e_j,e_l))` of a uniform normal product form a smooth array on every slice. The second
slice inequality of the fixed trace theorem bounds their norms over the sections by the norms of `Γ`
and `(e_iΓ)_i` over the slice with a numerical constant, at both caps too.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open FixedPhase (traceConstant)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Section.Critical (arrayRate arrayRate_frame gradientConstant_two halfConstant_planar
  planarConstant)
open Strategy (Sign)
open Strichartz (Gamma)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

namespace Lapse.UniformProduct

variable {S Λ : ℝ} (D : UniformProduct S Λ)

/-- The coefficients of the connection setting are the entries of the array `Γ`. -/
theorem gamma_setting (i k l : Fin 3) (p : D.times × Space) :
    Gamma D.setting i k l p = D.gamma (i,k,l) (incl p) := by
  rw [D.gamma_eq _ (incl_mem p)]
  exact congrFun (congrFun (Framed.setting_A (hm := D.maximal) i.succ p) l.succ) k.succ

theorem gamma_smooth (a : Fin 3 × Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (D.gamma a) (slab S) :=
  (D.spatial_smooth _).congr fun _ hz => D.gamma_eq a hz

/-- The inequality `‖Γ‖_{L²(Σ_t)} + ‖(e_iΓ)_i‖_{L²(Σ_t)} ≤ η` at every time. -/
def ConnectionBound (η : ℝ) : Prop := ∀ t ∈ Icc 0 S,
  D.leafNorm t 2 D.gamma + D.leafNorm t 2 (D.d D.gamma) ≤ ENNReal.ofReal η

variable {D} {ι : Type*} [Fintype ι] {U : ι → Bel.ChartPoint → ℝ} {t : ℝ}

private theorem space_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Space → G) (x v : Space) : mvfderiv 𝓘(ℝ,Space) f x v = fderiv ℝ f x v :=
  congrArg (fun L : Space →L[ℝ] G => L v) mfderiv_eq_fderiv

/-- The derivative of a slab function along a slice. -/
theorem slice_rate {f : Bel.ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) (ht : t ∈ Icc 0 S)
    (x : Space) (i : Fin 3) : mvfderiv 𝓘(ℝ,Space) (fun x : Space => f (t,x)) x
        ((D.frameAt ht x).val i) = fderivWithin ℝ f (slab S) (t,x) (D.e i.succ (t,x)) := by
  have hz : ((t,x) : Bel.ChartPoint) ∈ slab S := ⟨ht,mem_univ _⟩
  have h₁ := ((hf _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₂ : HasFDerivAt (fun x : Space => ((t,x) : Bel.ChartPoint))
      (ContinuousLinearMap.inr ℝ ℝ Space) x := hasFDerivAt_prodMk_right t x
  have h₃ := h₁.comp_hasFDerivAt x h₂ (.of_forall fun y => ⟨ht,mem_univ _⟩)
  have he : (D.e i.succ (t,x)) = ((0:ℝ),(D.e i.succ (t,x)).2) :=
    Prod.ext (D.spatial_time hz i) rfl
  rw [D.frameAt_apply ht x i,space_derivative]
  refine (congrArg (fun L : Space →L[ℝ] ℝ => L (D.e i.succ (t,x)).2) h₃.fderiv).trans ?_
  change fderivWithin ℝ f (slab S) (t,x) (0,(D.e i.succ (t,x)).2) = _
  rw [← he]

/-- An array over a slice as a map into a Euclidean space. -/
def sliceArray (U : ι → Bel.ChartPoint → ℝ) (t : ℝ) (x : Space) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i (t,x)

theorem slice_smooth_array (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) (ht : t ∈ Icc 0 S) :
    ContMDiff 𝓘(ℝ,Space) 𝓘(ℝ,EuclideanSpace ℝ ι) ∞ (sliceArray U t) := by
  have hd : ContDiff ℝ ∞ fun x : Space => fun i => U i (t,x) := contDiff_pi.mpr fun i =>
    contDiffOn_univ.mp ((hU i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨ht,mem_univ _⟩)
  exact ((EuclideanSpace.equiv ι ℝ).symm.contDiff.comp hd).contMDiff

variable {g : Curvature.BilinearField 𝓘(ℝ,Space) Space}

/-- The two slice norms of the fixed trace theorem are the leaf norms of the product. -/
theorem array_norms (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) (ht : t ∈ Icc 0 S)
    (hg : IsRiemannian 𝓘(ℝ,Space) g) (he : g = D.leafMetric t) :
    eLpNorm (sliceArray U t) 2 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) =
        D.leafNorm t 2 U ∧
      eLpNorm (arrayRate hg (sliceArray U t)) 2
        (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) = D.leafNorm t 2 (D.d U) := by
  subst he
  have hv : hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) = D.leaf t :=
    (D.leaf_volume ht).symm
  rw [hv]
  constructor
  · refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    refine (EuclideanSpace.norm_eq _).trans ?_
    refine Eq.trans ?_ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => by
      rw [Real.norm_eq_abs,sq_abs]; rfl)
  · refine congrArg (fun f => eLpNorm f 2 (D.leaf t)) (funext fun x => ?_)
    refine (arrayRate_frame hg (D.frameAt ht x).property).trans (congrArg Real.sqrt ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : MDifferentiableAt 𝓘(ℝ,Space) 𝓘(ℝ,EuclideanSpace ℝ ι) (sliceArray U t) x :=
      (slice_smooth_array hU ht).mdifferentiable (by simp) x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs,sq_abs]
    refine congrArg (· ^ 2) ?_
    refine Eq.trans ?_ (slice_rate (D := D) (hU a) ht x i)
    rw [space_derivative,space_derivative]
    have hP := (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x
      hd.differentiableAt.hasFDerivAt
    exact (congrArg (fun L : Space →L[ℝ] ℝ => L ((D.frameAt ht x).val i)) hP.fderiv).symm

end Lapse.UniformProduct

namespace SignedFaces

variable {S Λ : ℝ} {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere)
    {v t : ℝ}

/-- Norms over a section in the leaf chart of the increasing phase. -/
theorem area_norm (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (ht : t ∈ Icc 0 S)
    {G : Type*} [NormedAddCommGroup G] (f : D.times × Space → G) (p : ℝ≥0∞) :
    eLpNorm f p (W.area σ θ v t) =
      eLpNorm (f ∘ slice ⟨t,ht⟩) p (((W.positive σ).leafChart ⟨t,ht⟩ θ e).chart v).area := by
  have hs : Icc 0 S ⊆ D.times.carrier := Subset.rfl
  have hc : ((W.positive σ).nullSlab θ e hs v D.length).carrier =
      {p | W.U σ (p,θ) = v ∧ cutClock D.times p ∈ Icc 0 S} := Set.ext fun p => and_comm
  have h : W.area σ θ v t = ((W.positive σ).nullSlab θ e hs v D.length).areaAt t :=
    (W.signed σ θ).sectionArea_chart _ hc Subset.rfl ht
  rw [h]
  exact (W.positive σ).section_norm θ e hs v D.length f p ht

/-- The numerical constant `C_*` of the array trace. -/
def arrayConstant : ℝ := traceConstant 2 planarConstant 2

theorem arrayConstant_pos : 0 < arrayConstant := FixedPhase.trace_pos _ _ (by norm_num)

/-- `‖Γ(t)‖_{L^p(P_t)} ≤ C_* η` for `2 ≤ p ≤ 4` on every section, at both caps too. -/
theorem connection_trace {η : ℝ} (h : D.ConnectionBound η) {p : ℝ≥0∞} (hp₂ : 2 ≤ p)
    (hp₄ : p ≤ 4) (ht : t ∈ Icc 0 S) :
    eLpNorm (gammaSize D) p (W.area σ θ v t) ≤ ENNReal.ofReal (arrayConstant * η) := by
  obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :=
    ⟨(stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))⟩
  have hU := D.gamma_smooth
  have hg : Curvature.inducedField 𝓘(ℝ,Space) A (slice (⟨t,ht⟩ : D.times)) D.field =
      D.leafMetric t := funext fun x => ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun w => D.slice_metric ⟨t,ht⟩ x u w
  have hn := UniformProduct.array_norms (D := D) hU ht
    ((W.positive σ).slab.slice_metric ⟨t,ht⟩) hg
  have key := ((W.positive σ).array_trace θ e (EuclideanSpace.basisFun (Fin 3) ℝ) ⟨t,ht⟩ v
    gradientConstant_two halfConstant_planar
    (UniformProduct.slice_smooth_array hU ht)).2 p hp₂ hp₄
  rw [W.area_norm σ θ e ht]
  have he : eLpNorm (gammaSize D ∘ slice ⟨t,ht⟩) p
      (((W.positive σ).leafChart ⟨t,ht⟩ θ e).chart v).area =
      eLpNorm (UniformProduct.sliceArray D.gamma t) p
        (((W.positive σ).leafChart ⟨t,ht⟩ θ e).chart v).area := by
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans ?_
    refine Eq.trans ?_ (EuclideanSpace.norm_eq _).symm
    refine congrArg Real.sqrt ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs,sq_abs,D.gamma_setting]
    rfl
  rw [he]
  refine key.trans ?_
  rw [ENNReal.ofReal_mul arrayConstant_pos.le]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (h t ht)) _
  exact congrArg₂ (· + ·) hn.1 hn.2

end SignedFaces
end Curvature.Optical
