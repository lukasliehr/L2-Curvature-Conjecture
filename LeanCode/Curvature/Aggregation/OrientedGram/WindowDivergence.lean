import Curvature.Measure.Coarea.SlabDivergence.Joint
import Curvature.Optical.HessianProjection.Divergence

/-!
# The divergence on a closed time window

Item (1) of Remark `st:a17-oriented-gram:background`. A complexified section `J = V + iW` is the
pair of its real and its imaginary part, and `dt`, the differentials and the divergence are extended
complex linearly. The product rule `Div (fJ) = f Div J + df(J)` only needs local C¹ extensions of
`f` and `J` at the point, so it holds for local sections and on the two caps of the window.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Chart Coarea
open TimeCut (Cut)

/-! ### The product rule in a chart -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `m⁻¹ ∑ ∂_α(m f J^α) = f m⁻¹ ∑ ∂_α(m J^α) + ∑ (∂_α f) J^α` for a positive density `m`. -/
theorem chart_product {m f : E → ℝ} {Y : E → E} {x : E} (hm : DifferentiableAt ℝ m x)
    (h₀ : m x ≠ 0) (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    (m x)⁻¹ * traceL (fderiv ℝ (fun y => m y • (f y • Y y)) x) =
      f x * ((m x)⁻¹ * traceL (fderiv ℝ (fun y => m y • Y y) x)) + fderiv ℝ f x (Y x) := by
  let Z := fun y => m y • Y y
  have hZ : DifferentiableAt ℝ Z x := hm.smul hY
  have he : (fun y => m y • (f y • Y y)) = fun y => f y • Z y :=
    funext fun y => smul_comm _ _ _
  have hd : fderiv ℝ (fun y => f y • Z y) x =
      f x • fderiv ℝ Z x + (fderiv ℝ f x).smulRight (Z x) :=
    (hf.hasFDerivAt.fun_smul hZ.hasFDerivAt).fderiv
  have ht (v : E →L[ℝ] ℝ) (w : E) : traceL (v.smulRight w) = v w :=
    LinearMap.trace_smulRight v.toLinearMap w
  rw [he,hd,map_add,map_smul,ht]
  change (m x)⁻¹ * (f x * traceL (fderiv ℝ Z x) + fderiv ℝ f x (m x • Y x)) =
    f x * ((m x)⁻¹ * traceL (fderiv ℝ Z x)) + fderiv ℝ f x (Y x)
  rw [map_smul,smul_eq_mul]
  field_simp

end Flat

/-! ### Local sections over the window -/

section Local

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {A : Set M} {f : M → ℝ} {V W : ∀ p : M, TangentSpace I p} {p : M}

/-- `V` is of class C¹ near `p` on `A`, by a local C¹ extension in the chart at `p`. -/
def LocalField (I : ModelWithCorners ℝ E H) (A : Set M) (V : ∀ p : M, TangentSpace I p)
    (p : M) : Prop := ∃ Y U, FieldRepOn I A V p p Y U

/-- `f` is of class C¹ near `p` on `A`, by a local C¹ extension in the chart at `p`. -/
def LocalScalar (I : ModelWithCorners ℝ E H) (A : Set M) (f : M → ℝ) (p : M) : Prop :=
  ∃ F U, ScalarRepOn I A f p p F U

theorem localField_of (hV : IsC1FieldOn I A V) (hp : p ∈ A) : LocalField I A V p :=
  hV p hp p (mem_extChartAt_source p)

theorem localScalar_of (hf : IsC1ScalarOn I A f) (hp : p ∈ A) : LocalScalar I A f p :=
  hf p hp p (mem_extChartAt_source p)

theorem LocalField.smul (hV : LocalField I A V p) (hf : LocalScalar I A f p) :
    LocalField I A (fun q => f q • V q) p := by
  obtain ⟨Y,U,C⟩ := hV
  obtain ⟨F,W,D⟩ := hf
  exact ⟨_,_,C.smul D⟩

theorem LocalField.add (hV : LocalField I A V p) (hW : LocalField I A W p) :
    LocalField I A (fun q => V q + W q) p := by
  obtain ⟨Y,U,C⟩ := hV
  obtain ⟨Z,O,D⟩ := hW
  exact ⟨fun y => Y y + Z y,U ∩ O,C.isOpen.inter D.isOpen,⟨C.mem,D.mem⟩,
    (C.regular.mono inter_subset_left).add (D.regular.mono inter_subset_right),
    fun z hz hs hu => by rw [C.agrees z hz hs hu.1,D.agrees z hz hs hu.2,map_add]⟩

theorem LocalScalar.neg (hf : LocalScalar I A f p) : LocalScalar I A (fun q => -f q) p := by
  obtain ⟨F,U,D⟩ := hf
  exact ⟨fun y => -F y,U,D.isOpen,D.mem,D.regular.neg,
    fun z hz hs hu => congrArg Neg.neg (D.agrees z hz hs hu)⟩

theorem localScalar_const (c : ℝ) : LocalScalar I A (fun _ => c) p :=
  ⟨fun _ => c,univ,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ _ _ => rfl⟩

end Local

section Window

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {K : Time.Domain}
    (C : TimeCut.Structure I t K) (hg : IsLorentzian I g) {V W : ∀ p : M, TangentSpace I p}
    {f : M → ℝ} (p : Cut t K)

include C hg

/-- `Div (fV) = f Div V + df(V)` on the closed window, for real local C¹ data. -/
theorem divergenceOn_smul (hV : LocalField I (t ⁻¹' K.carrier) V p.val)
    (hf : LocalScalar I (t ⁻¹' K.carrier) f p.val) :
    divergenceOn I g (t ⁻¹' K.carrier) (fun q => f q • V q) p.val =
      f p.val * divergenceOn I g (t ⁻¹' K.carrier) V p.val +
        derivativeOn I (t ⁻¹' K.carrier) f V p.val := by
  let b := stdOrthonormalBasis ℝ E
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV
  obtain ⟨F,O,Φ⟩ := hf
  obtain ⟨G,Q,B⟩ := hg.toSmoothMetric.local_extension p.val p.val ha
  let x := extChartAt I p.val p.val
  have hF : DifferentiableAt ℝ F x :=
    (Φ.regular.contDiffAt (Φ.isOpen.mem_nhds Φ.mem)).differentiableAt one_ne_zero
  have hρ : DifferentiableAt ℝ (fun y => metricDensity b (G y)) x :=
    ((B.metric.density_smooth b).contDiffAt (B.metric.isOpen.mem_nhds B.mem)).differentiableAt
      (by simp)
  have hY : DifferentiableAt ℝ Y x :=
    (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  have hρ₀ : metricDensity b (G x) ≠ 0 :=
    (metricDensity_pos b (B.metric.invertible _ B.mem)).ne'
  rw [C.divergenceOn_extension B (D.smul Φ),C.divergenceOn_extension B D,
    C.derivativeOn_extension Φ,← D.agrees p.val p.property ha D.mem,
    ← Φ.agrees p.val p.property ha Φ.mem]
  exact chart_product hρ hρ₀ hF hY

theorem divergenceOn_add (hV : LocalField I (t ⁻¹' K.carrier) V p.val)
    (hW : LocalField I (t ⁻¹' K.carrier) W p.val) :
    divergenceOn I g (t ⁻¹' K.carrier) (fun q => V q + W q) p.val =
      divergenceOn I g (t ⁻¹' K.carrier) V p.val +
        divergenceOn I g (t ⁻¹' K.carrier) W p.val := by
  let b := stdOrthonormalBasis ℝ E
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV
  obtain ⟨Z,O,D'⟩ := hW
  obtain ⟨G,Q,B⟩ := hg.toSmoothMetric.local_extension p.val p.val ha
  let x := extChartAt I p.val p.val
  have hρ : DifferentiableAt ℝ (fun y => metricDensity b (G y)) x :=
    ((B.metric.density_smooth b).contDiffAt (B.metric.isOpen.mem_nhds B.mem)).differentiableAt
      (by simp)
  have hY : DifferentiableAt ℝ Y x :=
    (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  have hZ : DifferentiableAt ℝ Z x :=
    (D'.regular.contDiffAt (D'.isOpen.mem_nhds D'.mem)).differentiableAt one_ne_zero
  have R : FieldRepOn I (t ⁻¹' K.carrier) (fun q => V q + W q) p.val p.val
      (fun y => Y y + Z y) (U ∩ O) :=
    ⟨D.isOpen.inter D'.isOpen,⟨D.mem,D'.mem⟩,(D.regular.mono inter_subset_left).add
      (D'.regular.mono inter_subset_right),fun z hz hs hu => by
        rw [D.agrees z hz hs hu.1,D'.agrees z hz hs hu.2,map_add]⟩
  rw [C.divergenceOn_extension B R,C.divergenceOn_extension B D,C.divergenceOn_extension B D',
    ← mul_add,← map_add]
  congr 2
  simp only [smul_add]
  exact fderiv_fun_add (hρ.smul hY) (hρ.smul hZ)

end Window

/-! ### Complexified sections -/

section Complex

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The divergence of `J = V + iW` over the set `A`. -/
def complexDivergenceOn (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (A : Set M)
    (V W : ∀ p : M, TangentSpace I p) (p : M) : ℂ :=
  complexPart (divergenceOn I g A V p) (divergenceOn I g A W p)

/-- The derivative `df(J) = df(V) + i df(W)` of a complex scalar over the set `A`. -/
def complexDerivativeOn (I : ModelWithCorners ℝ E H) (A : Set M) (f : M → ℂ)
    (V W : ∀ p : M, TangentSpace I p) (p : M) : ℂ :=
  complexPart (derivativeOn I A (fun q => (f q).re) V p)
      (derivativeOn I A (fun q => (f q).im) V p) +
    complexPart (derivativeOn I A (fun q => (f q).re) W p)
      (derivativeOn I A (fun q => (f q).im) W p) * Complex.I

variable [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {K : Time.Domain}
    (C : TimeCut.Structure I t K) (hg : IsLorentzian I g) {V W V' W' : ∀ p : M, TangentSpace I p}
    {f : M → ℂ} (p : Cut t K)

include C in
omit [FiniteDimensional ℝ E] in
private theorem derivativeOn_neg {h : M → ℝ} :
    derivativeOn I (t ⁻¹' K.carrier) (fun q => -h q) V p.val =
      -derivativeOn I (t ⁻¹' K.carrier) h V p.val := by
  have he : (fun q => -h q) ∘ (extChartAt I p.val).symm =
      -(h ∘ (extChartAt I p.val).symm) := rfl
  rw [derivativeOn,derivativeOn,he,fderivWithin_neg (C.chartPart_unique p)]
  rfl

include C hg in
/-- `Div (fJ) = f Div J + df(J)` on the closed window, for a complex scalar `f` and a complexified
section `J = V + iW`, both local C¹ up to the caps. The real part of `fJ` is `(Re f)V - (Im f)W`,
its imaginary part is `(Re f)W + (Im f)V`. -/
theorem complexDivergenceOn_smul (hV : LocalField I (t ⁻¹' K.carrier) V p.val)
    (hW : LocalField I (t ⁻¹' K.carrier) W p.val)
    (hr : LocalScalar I (t ⁻¹' K.carrier) (fun q => (f q).re) p.val)
    (hi : LocalScalar I (t ⁻¹' K.carrier) (fun q => (f q).im) p.val) :
    complexDivergenceOn I g (t ⁻¹' K.carrier) (fun q => (f q).re • V q + (-(f q).im) • W q)
        (fun q => (f q).re • W q + (f q).im • V q) p.val =
      f p.val * complexDivergenceOn I g (t ⁻¹' K.carrier) V W p.val +
        complexDerivativeOn I (t ⁻¹' K.carrier) f V W p.val := by
  have h₁ := divergenceOn_add C hg p (hV.smul hr) (hW.smul hi.neg)
  have h₂ := divergenceOn_add C hg p (hW.smul hr) (hV.smul hi)
  rw [divergenceOn_smul C hg p hV hr,divergenceOn_smul C hg p hW hi.neg,derivativeOn_neg C p] at h₁
  rw [divergenceOn_smul C hg p hW hr,divergenceOn_smul C hg p hV hi] at h₂
  rw [complexDivergenceOn,h₁,h₂,complexDivergenceOn,complexDerivativeOn]
  simp only [complexPart]
  apply Complex.ext <;> (simp; ring)

include C hg in
/-- The divergence of complexified sections is complex linear. -/
theorem complexDivergenceOn_linear (hV : LocalField I (t ⁻¹' K.carrier) V p.val)
    (hW : LocalField I (t ⁻¹' K.carrier) W p.val)
    (hV' : LocalField I (t ⁻¹' K.carrier) V' p.val)
    (hW' : LocalField I (t ⁻¹' K.carrier) W' p.val) (c : ℂ) :
    complexDivergenceOn I g (t ⁻¹' K.carrier)
        (fun q => c.re • V q + (-c.im) • W q + V' q)
        (fun q => c.re • W q + c.im • V q + W' q) p.val =
      c * complexDivergenceOn I g (t ⁻¹' K.carrier) V W p.val +
        complexDivergenceOn I g (t ⁻¹' K.carrier) V' W' p.val := by
  have hc (r : ℝ) : LocalScalar I (t ⁻¹' K.carrier) (fun _ => r) p.val := localScalar_const r
  have hd (r : ℝ) (X : ∀ p : M, TangentSpace I p) :
      derivativeOn I (t ⁻¹' K.carrier) (fun _ => r) X p.val = 0 := by
    have he : (fun _ : M => r) ∘ (extChartAt I p.val).symm = fun _ => r := rfl
    rw [derivativeOn,he,fderivWithin_const_apply]
    rfl
  have h₁ := divergenceOn_add C hg p ((hV.smul (hc c.re)).add (hW.smul (hc (-c.im)))) hV'
  have h₂ := divergenceOn_add C hg p ((hW.smul (hc c.re)).add (hV.smul (hc c.im))) hW'
  rw [divergenceOn_add C hg p (hV.smul (hc c.re)) (hW.smul (hc (-c.im))),
    divergenceOn_smul C hg p hV (hc c.re),divergenceOn_smul C hg p hW (hc (-c.im)),hd,hd] at h₁
  rw [divergenceOn_add C hg p (hW.smul (hc c.re)) (hV.smul (hc c.im)),
    divergenceOn_smul C hg p hW (hc c.re),divergenceOn_smul C hg p hV (hc c.im),hd,hd] at h₂
  rw [complexDivergenceOn,h₁,h₂,complexDivergenceOn,complexDivergenceOn]
  simp only [complexPart]
  refine Complex.ext ?_ ?_
  · simp
    ring
  · simp

end Complex

end Curvature.Aggregation.OrientedGram
