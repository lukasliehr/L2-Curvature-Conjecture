import Curvature.Optical.ShortNull.Half.Scalar
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The half norm of a scalar function on a comparable plane

Definition `st:short-null:setting` (3) for a plane in its global chart
and `𝕂 = ℝ` or `ℂ`. A scalar is read in `ℂ`. The norm is the preimage
norm of the fourth root of the resolvent and is infinite off its range,
in particular off `L²`. For real scalars this is the restriction of the
complex construction to the fixed space of conjugation.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar
open Heat.Plane (Comparable X)

attribute [local instance] InnerProductSpace.complexToReal

section Scalars
variable {𝕂 α : Type*} [RCLike 𝕂]

/-- Reading a real or complex scalar in `ℂ`. -/
def complexify (f : α → 𝕂) : α → ℂ := fun x => RCLike.map 𝕂 ℂ (f x)

@[simp] theorem complexify_complex (f : α → ℂ) : complexify f = f := by
  funext x
  simp [complexify]

@[simp] theorem complexify_real (f : α → ℝ) : complexify f = fun x => (f x : ℂ) := by
  funext x
  simp [complexify]

theorem norm_map (z : 𝕂) : ‖RCLike.map 𝕂 ℂ z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [RCLike.norm_sq_eq_def,RCLike.norm_sq_eq_def]
  simp

theorem norm_complexify (f : α → 𝕂) (x : α) : ‖complexify f x‖ = ‖f x‖ := norm_map _

theorem complexify_comp {β : Type*} (f : α → 𝕂) (φ : β → α) :
    complexify (f ∘ φ) = complexify f ∘ φ := rfl

theorem map_map (z : 𝕂) : RCLike.map ℂ 𝕂 (RCLike.map 𝕂 ℂ z) = z := by
  simp

variable [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {f : α → 𝕂}

theorem complexify_measurable :
    AEStronglyMeasurable (complexify f) μ ↔ AEStronglyMeasurable f μ := by
  constructor
  · intro h
    have hh := (RCLike.map ℂ 𝕂).continuous.comp_aestronglyMeasurable h
    refine hh.congr (.of_forall fun x => map_map _)
  · exact fun h => (RCLike.map 𝕂 ℂ).continuous.comp_aestronglyMeasurable h

theorem eLpNorm_complexify (f : α → 𝕂) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (complexify f) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae (.of_forall (norm_complexify f))

theorem memLp_complexify : MemLp (complexify f) p μ ↔ MemLp f p μ := by
  rw [MemLp,MemLp,complexify_measurable,eLpNorm_complexify]

end Scalars

variable {𝕂 : Type*} [RCLike 𝕂] {c : ℝ} (P : Comparable c)

open Classical in
/-- The extended half norm of a scalar function, infinite outside the space. -/
def half (f : X → 𝕂) : ℝ≥0∞ :=
  if h : MemLp (complexify f) 2 P.μ then rangeSize (form P) (h.toLp _) else ⊤

theorem half_of_memLp {f : X → 𝕂} (h : MemLp (complexify f) 2 P.μ) :
    half P f = rangeSize (form P) (h.toLp _) := dif_pos h

theorem half_top {f : X → 𝕂} (h : ¬MemLp f 2 P.μ) : half P f = ⊤ :=
  dif_neg (mt memLp_complexify.mp h)

/-- Only the class for Lebesgue measure matters. -/
theorem half_congr {f g : X → 𝕂} (h : f =ᵐ[volume] g) : half P f = half P g := by
  have he : complexify f =ᵐ[P.μ] complexify g :=
    P.ae_iff.mpr (h.mono fun x hx => congrArg (RCLike.map 𝕂 ℂ) hx)
  by_cases hf : MemLp (complexify f) 2 P.μ
  · rw [half_of_memLp P hf,half_of_memLp P ((memLp_congr_ae he).mp hf)]
    exact congrArg _ (MemLp.toLp_congr _ _ he)
  · rw [half,half,dif_neg hf,dif_neg (mt (memLp_congr_ae he).mpr hf)]

theorem half_complexify (f : X → 𝕂) : half P (complexify f) = half P f := by
  by_cases h : MemLp f 2 P.μ
  · have h₁ := memLp_complexify.mpr h
    have h₂ : MemLp (complexify (complexify f)) 2 P.μ := memLp_complexify.mpr h₁
    rw [half_of_memLp P h₁,half_of_memLp P h₂]
    exact congrArg _ (MemLp.toLp_congr _ _ (.of_eq (complexify_complex _)))
  · rw [half_top P h,half_top P (mt memLp_complexify.mp h)]

theorem half_class (u : Lp ℂ 2 P.μ) : half P ⇑u = rangeSize (form P) u := by
  have h : MemLp (complexify ⇑u) 2 P.μ := by rw [complexify_complex]; exact Lp.memLp u
  rw [half_of_memLp P h]
  congr 1
  refine Lp.ext (h.coeFn_toLp.trans (.of_eq (complexify_complex _)))

section Complex

/-- The norm on the range of the fourth root is the norm of the preimage. -/
theorem half_quarter (h : Lp ℂ 2 P.μ) : half P ⇑((form P).quarter h) = ‖h‖ₑ := by
  rw [half_class,rangeSize_apply]

theorem half_finite {f : X → ℂ} :
    half P f < ⊤ ↔ ∃ h : Lp ℂ 2 P.μ, ⇑((form P).quarter h) =ᵐ[P.μ] f := by
  constructor
  · intro hf
    have hm : MemLp (complexify f) 2 P.μ := by
      by_contra hn
      exact hf.ne (dif_neg hn)
    rw [half_of_memLp P hm,rangeSize_finite] at hf
    obtain ⟨h,hh⟩ := hf
    refine ⟨h,?_⟩
    rw [hh]
    exact hm.coeFn_toLp.trans (.of_eq (complexify_complex _))
  · rintro ⟨h,hh⟩
    rw [← half_congr P (P.ae_iff.mp hh),half_quarter]
    exact enorm_lt_top

end Complex

section Real

/-- Real classes in the complex space. -/
def ofRealL2 (μ : Measure X) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

theorem ofRealL2_ae {μ : Measure X} (u : Lp ℝ 2 μ) :
    ⇑(ofRealL2 μ u) =ᵐ[μ] fun x => (u x : ℂ) := Complex.ofRealCLM.coeFn_compLpL u

theorem norm_ofRealL2 {μ : Measure X} (u : Lp ℝ 2 μ) : ‖ofRealL2 μ u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ((ofRealL2_ae u).mono fun x hx => ?_))
  rw [hx,Complex.norm_real]

theorem ofRealL2_fixed (u : Lp ℝ 2 P.μ) : ofRealL2 P.μ u ∈ (realForm P).ambient.fixed := by
  refine Lp.ext ((Heat.Conjugation.scalar.onLp_ae _).trans ?_)
  filter_upwards [ofRealL2_ae u] with x hx
  rw [hx]
  exact Complex.conj_ofReal _

/-- The real scalar classes are exactly the fixed space of the complex realization. -/
def realEquiv : Lp ℝ 2 P.μ ≃ₗᵢ[ℝ] (realForm P).ambient.fixed :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ofRealL2 P.μ).toLinearMap.codRestrict _ (ofRealL2_fixed P)
      norm_map' := norm_ofRealL2 } <| by
    intro x
    have hx : ∀ᵐ y ∂P.μ, conj (x.val y) = x.val y :=
      (Heat.Conjugation.scalar.mem_fixedLp x.val).mp x.property
    let r : Lp ℝ 2 P.μ := Complex.reCLM.compLpL 2 P.μ x.val
    refine ⟨r,Subtype.ext (Lp.ext ((ofRealL2_ae r).trans ?_))⟩
    filter_upwards [hx,Complex.reCLM.coeFn_compLpL (μ := P.μ) x.val] with y hy hr
    rw [show r y = _ from hr]
    exact Complex.conj_eq_iff_re.mp hy

theorem realEquiv_apply (u : Lp ℝ 2 P.μ) : (realEquiv P u : Lp ℂ 2 P.μ) = ofRealL2 P.μ u := rfl

/-- The fourth root of the resolvent on real scalar classes. -/
def realQuarter : Lp ℝ 2 P.μ →L[ℝ] Lp ℝ 2 P.μ :=
  ((realEquiv P).symm.toLinearIsometry.toContinuousLinearMap.comp
    (realForm P).fixedQuarter).comp (realEquiv P).toLinearIsometry.toContinuousLinearMap

theorem ofRealL2_quarter (h : Lp ℝ 2 P.μ) :
    ofRealL2 P.μ (realQuarter P h) = (form P).quarter (ofRealL2 P.μ h) := by
  rw [← realEquiv_apply,← realEquiv_apply,← (realForm P).fixedQuarter_apply]
  exact congrArg Subtype.val ((realEquiv P).apply_symm_apply _)

theorem realQuarter_injective : Function.Injective (realQuarter P) :=
  (realEquiv P).symm.injective.comp
    ((realForm P).fixedQuarter_injective.comp (realEquiv P).injective)

theorem half_ofReal (u : Lp ℝ 2 P.μ) : half P ⇑u = rangeSize (form P) (ofRealL2 P.μ u) := by
  rw [← half_class,← half_complexify P ⇑u,complexify_real]
  exact half_congr P (P.ae_iff.mp (ofRealL2_ae u).symm)

/-- The real half norm formed inside the real space agrees with the complex one. -/
theorem half_real (u : Lp ℝ 2 P.μ) :
    half P ⇑u = realRangeSize (realForm P) (realEquiv P u) := by
  rw [half_ofReal,realRangeSize_eq,realEquiv_apply]

theorem half_realQuarter (h : Lp ℝ 2 P.μ) : half P ⇑(realQuarter P h) = ‖h‖ₑ := by
  rw [half_ofReal,ofRealL2_quarter,rangeSize_apply,← ofReal_norm,norm_ofRealL2,ofReal_norm]

theorem half_real_finite {f : X → ℝ} :
    half P f < ⊤ ↔ ∃ h : Lp ℝ 2 P.μ, ⇑(realQuarter P h) =ᵐ[P.μ] f := by
  constructor
  · intro hf
    have hm : MemLp f 2 P.μ := by
      by_contra hn
      exact hf.ne (half_top P hn)
    have hu := half_congr P (P.ae_iff.mp hm.coeFn_toLp)
    rw [← hu,half_real] at hf
    obtain ⟨y,hy⟩ : realEquiv P (hm.toLp f) ∈ (realForm P).fixedQuarter.range := by
      by_contra hn
      exact hf.ne (iInf₂_eq_top.mpr fun y hy => (hn ⟨y,hy⟩).elim)
    refine ⟨(realEquiv P).symm y,?_⟩
    have he : realQuarter P ((realEquiv P).symm y) = hm.toLp f := by
      apply (realEquiv P).injective
      refine ((realEquiv P).apply_symm_apply _).trans ?_
      refine Eq.trans ?_ hy
      exact congrArg (realForm P).fixedQuarter ((realEquiv P).apply_symm_apply y)
    rw [he]
    exact hm.coeFn_toLp
  · rintro ⟨h,hh⟩
    rw [← half_congr P (P.ae_iff.mp hh),half_realQuarter]
    exact enorm_lt_top

end Real
end Curvature.Optical.ShortNull
