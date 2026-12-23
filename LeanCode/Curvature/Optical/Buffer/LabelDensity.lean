import Curvature.Analysis.PositiveMatrix
import Curvature.Optical.Buffer.Charts
import Curvature.Optical.Buffer.LevelArea
import Curvature.Optical.NormalRays.Momentum.Regular
import Curvature.Optical.PhaseSlab.Faces

/-!
# Volume and area densities in optical labels

For the face measure in `st:fm093-2:buffer-input` and for `st:fd093-1:optical-density`. Let `y ∈ ℝ²`
be the coordinates of the covector label in an orthonormal basis of `T_ω𝕊²`. The chart
`(v,y) ↦ X(t;v,y)` pulls back the metric `g_t` to a form between `A⁻²` and `A²` times the
Euclidean one. Its Gram determinants give the densities of `dμ_t` against `dv dy`, of the
sections `P_{t,v,ω}` against `dy` and of the faces `H_{v,ω}` against `dt dy`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst label_norm)
open Parabolic (spatialDeriv)
open Slab (side Germ)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The coordinates `(v,y₀,y₁)` preserve the Lebesgue measures. -/
theorem join_preserving :
    MeasurePreserving NormalizedPhase.join ((volume : Measure ℝ).prod (volume : Measure R₂))
      volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h₂ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h := (PiLp.volume_preserving_toLp (Fin 3)).comp (h₂.comp h₁)
  have he : WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ∘
      Prod.map id WithLp.ofLp = NormalizedPhase.join := funext fun z => by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact NormalizedPhase.join_zero z
    · exact NormalizedPhase.join_succ z j
  rw [← he]
  exact h

/-- The pull-back of a form by a linear map is smooth in both. -/
theorem bilinearComp_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiff ℝ ∞ fun q : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) => q.1.bilinearComp q.2 q.2 :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_clm_apply_iff.mpr fun _ =>
    (contDiff_fst.clm_apply (contDiff_snd.clm_apply contDiff_const)).clm_apply
      (contDiff_snd.clm_apply contDiff_const)

section Gram

variable {d : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Gram matrix of a form on the images of the standard basis under a linear map. -/
def gram (F : E →L[ℝ] E →L[ℝ] ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) :
    Matrix (Fin d) (Fin d) ℝ :=
  .of fun i k => F (L (EuclideanSpace.basisFun _ ℝ i)) (L (EuclideanSpace.basisFun _ ℝ k))

variable (F : E →L[ℝ] E →L[ℝ] ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E)

theorem gram_quadratic (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ gram F L *ᵥ v.ofLp = F (L v) (L v) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hg : gram F L = Chart.gram (F.bilinearComp L L) b := by
    ext i k
    rw [Chart.gram_apply]
    simp only [b,OrthonormalBasis.coe_toBasis]
    rfl
  have he : b.equivFun.symm v.ofLp = v := by
    apply b.equivFun.symm_apply_eq.mpr
    ext i
    simp [b]
  rw [hg,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec,he]
  rfl

/-- If the form lies between `a⁻²` and `a²` times the square norm, the density `√det` lies between
`a⁻ᵈ` and `aᵈ`. -/
theorem gram_bounds (hs : ∀ v w, F v w = F w v) {a : ℝ} (ha : 1 ≤ a)
    (hb : ∀ v, (a^2)⁻¹ * ‖v‖^2 ≤ F (L v) (L v) ∧ F (L v) (L v) ≤ a^2 * ‖v‖^2) :
    0 < (gram F L).det ∧ (a^d)⁻¹ ≤ √(gram F L).det ∧ √(gram F L).det ≤ a^d := by
  have h0 := zero_lt_one.trans_le ha
  have h2 : 1 ≤ a^2 := one_le_pow₀ ha
  have hm : (gram F L).IsSymm := .ext fun i k => hs _ _
  obtain ⟨-,⟨hl,hu⟩,-⟩ := positive_matrix_bounds hm (inv_pos.mpr (pow_pos h0 2))
    ((inv_le_one_of_one_le₀ h2).trans h2) (fun v => by rw [gram_quadratic]; exact hb v)
  have he : (a^2)^d = (a^d)^2 := by ring
  have hq : ((a^2)⁻¹)^d = ((a^d)⁻¹)^2 := by rw [inv_pow,inv_pow,he]
  rw [hq] at hl
  rw [he] at hu
  have hd := (pow_pos (inv_pos.mpr (pow_pos h0 d)) 2).trans_le hl
  exact ⟨hd,Real.le_sqrt_of_sq_le hl,(Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (by positivity))⟩

theorem gram_smooth : ContDiff ℝ ∞ fun F : E →L[ℝ] E →L[ℝ] ℝ => (gram F L).det := by
  simp only [Matrix.det_apply',gram,Matrix.of_apply]
  exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ =>
    (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const)

/-- The density of a smooth family of positive forms is smooth up to the caps. -/
theorem gram_germ [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Set ℝ}
    {F : ℝ × G → E →L[ℝ] E →L[ℝ] ℝ} {z : ℝ × G} (hF : Germ I F z) (hz : z ∈ side I G)
    (hp : 0 < (gram (F z) L).det) : Germ I (fun p => √(gram (F p) L).det) z :=
  hF.postcomp hz (a := fun F => √(gram F L).det)
    (isOpen_lt continuous_const (gram_smooth L).continuous) hp
    ((gram_smooth L).contDiffOn.sqrt fun F (h : 0 < (gram F L).det) => h.ne')

end Gram

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)

/-- The inverse optical chart in the label coordinates `(v,y) ∈ ℝ × ℝ²`. -/
def chart (p : ℝ × (ℝ × R₂)) : Space := NormalizedPhase.cut (B.X θ) a p

/-- The metric `g_t` in the label coordinates. -/
def labelForm (p : ℝ × (ℝ × R₂)) : (ℝ × R₂) →L[ℝ] (ℝ × R₂) →L[ℝ] ℝ :=
  (B.slab.slice (p.1,B.chart a p)).bilinearComp (spatialDeriv (B.chart a) p)
    (spatialDeriv (B.chart a) p)

theorem length_sq {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (v : Space) :
    B.slab.length p v^2 = B.slab.slice p v v :=
  Real.sq_sqrt ((mul_nonneg (inv_nonneg.mpr B.Λ_pos.le) (sq_nonneg _)).trans
    (B.lower p.1 hp p.2 v))

theorem labelForm_symm {p : ℝ × (ℝ × R₂)} (hp : p.1 ∈ Icc 0 S) (w w' : ℝ × R₂) :
    B.labelForm a p w w' = B.labelForm a p w' w := B.slice_symm hp _ _ _

/-- The Gram matrix of the pulled back metric in the coordinates `(v,y₀,y₁)`. -/
def volumeMatrix (p : ℝ × (ℝ × R₂)) : Matrix (Fin 3) (Fin 3) ℝ :=
  gram (B.labelForm a p) NormalizedPhase.join.symm

/-- The Gram matrix of the pulled back metric on the planes `v = const`. -/
def sectionMatrix (p : ℝ × (ℝ × R₂)) : Matrix (Fin 2) (Fin 2) ℝ :=
  gram (B.labelForm a p) (ContinuousLinearMap.inr ℝ ℝ R₂)

/-- The density of the slice volume against `dv dy`. -/
def volumeDensity (p : ℝ × (ℝ × R₂)) : ℝ := √(B.volumeMatrix a p).det

/-- The density of the section areas against `dy`. -/
def areaDensity (p : ℝ × (ℝ × R₂)) : ℝ := √(B.sectionMatrix a p).det

namespace Charts

variable {B} (h : B.Charts A) {t : ℝ}
include h

theorem chart_smooth : Slab.Smooth (Icc 0 S) (B.chart a) :=
  NormalizedPhase.cut_smooth a (h.slices θ)

theorem u_chart (ht : t ∈ Icc 0 S) (z : ℝ × R₂) : B.u (t,B.chart a (t,z),θ) = z.1 :=
  NormalizedPhase.cut_value a (h.slices θ) ht z

theorem labelForm_smooth : Slab.Smooth (Icc 0 S) (B.labelForm a) := fun z hz => by
  have hc := h.chart_smooth a z hz
  have hg : Germ (Icc 0 S) (fun p => B.slab.slice (p.1,B.chart a p)) z :=
    (B.slice_smooth (z.1,B.chart a z) ⟨hz.1,mem_univ _⟩).substitute hc hz Subset.rfl
  have hp := Exterior.ScaledPhase.germ_pair hg hc.spatial
  exact hp.postcomp hz isOpen_univ (mem_univ _) bilinearComp_smooth.contDiffOn

/-- The differential of the chart inverts that of the optical map. -/
theorem label_deriv (ht : t ∈ Icc 0 S) (z w : ℝ × R₂) :
    fderiv ℝ (Ψ B.u t θ) (B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) w) = label a w := by
  have hc := ((h.chart_smooth a).spatial ht).differentiable (by simp) z
  have hΨ := ((h.slices θ).smooth.spatial ht).differentiable (by simp) (B.chart a (t,z))
  have hd := hΨ.hasFDerivAt.comp z hc.hasFDerivAt
  have he : (fun x => Ψ B.u t θ x) ∘ (fun z => B.chart a (t,z)) = label a :=
    funext fun z => h.right θ ht (label a z)
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (label a).toContinuousLinearMap.hasFDerivAt) w

/-- The pulled back metric lies between `A⁻²` and `A²` times the Euclidean one. -/
theorem labelForm_bounds (ht : t ∈ Icc 0 S) (z w : ℝ × R₂) :
    (A^2)⁻¹ * ‖label a w‖^2 ≤ B.labelForm a (t,z) w w ∧
      B.labelForm a (t,z) w w ≤ A^2 * ‖label a w‖^2 := by
  have h0 := zero_lt_one.trans_le h.one_le
  have hl : B.slab.length (t,B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) w)^2 =
      B.labelForm a (t,z) w w := B.length_sq (p := (t,_)) ht _
  have hf := h.forward t ht θ (B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) w)
  have hi := h.inverse t ht θ (B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) w)
  rw [h.label_deriv a ht] at hf hi
  have hn := length_nonneg B.slab (t,B.chart a (t,z)) (spatialDeriv (B.chart a) (t,z) w)
  rw [← hl,← mul_pow,inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg (label a w)) hf 2,pow_le_pow_left₀ hn hi 2⟩

omit h in
theorem norm_section (y : R₂) : ‖label a (ContinuousLinearMap.inr ℝ ℝ R₂ y)‖ = ‖y‖ := by
  have h := label_norm a (0,y)
  rw [show ((0:ℝ),y).1 = 0 from rfl,zero_pow two_ne_zero,zero_add] at h
  exact (pow_left_inj₀ (norm_nonneg (label a (0,y))) (norm_nonneg y) two_ne_zero).mp h

omit h in
theorem norm_volume (y : Space) : ‖label a (NormalizedPhase.join.symm y)‖ = ‖y‖ := by
  have h := (label_norm a (NormalizedPhase.join.symm y)).trans (NormalizedPhase.join_norm _).symm
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact (pow_left_inj₀ (norm_nonneg (label a (NormalizedPhase.join.symm y))) (norm_nonneg y)
    two_ne_zero).mp h

/-- The volume density lies between `A⁻³` and `A³`. -/
theorem volumeDensity_bounds (ht : t ∈ Icc 0 S) (z : ℝ × R₂) : 0 < (B.volumeMatrix a (t,z)).det ∧
    (A^3)⁻¹ ≤ B.volumeDensity a (t,z) ∧ B.volumeDensity a (t,z) ≤ A^3 :=
  gram_bounds _ _ (B.labelForm_symm a (p := (t,z)) ht) h.one_le fun v => by
    rw [← norm_volume a v]
    exact h.labelForm_bounds a ht z _

/-- The area density lies between `A⁻²` and `A²`. -/
theorem areaDensity_bounds (ht : t ∈ Icc 0 S) (z : ℝ × R₂) : 0 < (B.sectionMatrix a (t,z)).det ∧
    (A^2)⁻¹ ≤ B.areaDensity a (t,z) ∧ B.areaDensity a (t,z) ≤ A^2 :=
  gram_bounds _ _ (B.labelForm_symm a (p := (t,z)) ht) h.one_le fun v => by
    rw [← norm_section a v]
    exact h.labelForm_bounds a ht z _

theorem volumeDensity_smooth : Slab.Smooth (Icc 0 S) (B.volumeDensity a) := fun z hz =>
  gram_germ _ (h.labelForm_smooth a z hz) hz (h.volumeDensity_bounds a hz.1 z.2).1

theorem areaDensity_smooth : Slab.Smooth (Icc 0 S) (B.areaDensity a) := fun z hz =>
  gram_germ _ (h.labelForm_smooth a z hz) hz (h.areaDensity_bounds a hz.1 z.2).1

/-- The area of a section in the transported chart is `J(t,v,y) dy`. -/
theorem section_area (ht : t ∈ Icc 0 S) (v : ℝ) : PhaseSlab.sectionArea B.phase t v θ =
    (volume.withDensity fun y : R₂ => ENNReal.ofReal (B.areaDensity a (t,(v,y)))).map
      fun y => B.chart a (t,(v,y)) := by
  obtain ⟨e,he,-⟩ := NormalizedPhase.cut_slice a (h.slices θ) ht
  have hu (z : ℝ × R₂) : B.u (t,e z,θ) = z.1 := by
    rw [he]
    exact h.u_chart a ht z
  rw [PhaseSlab.sectionArea_eq B.phase ht (mem_univ θ),
    level_area (PhaseSlab.regular B.phase ht (mem_univ θ)) e hu v]
  have hY : (fun y : R₂ => e (v,y)) = fun y => B.chart a (t,(v,y)) := funext fun y => he (v,y)
  have hd (y w : R₂) : fderiv ℝ (fun y : R₂ => e (v,y)) y w =
      spatialDeriv (B.chart a) (t,(v,y)) (0,w) := by
    have h₁ := (((h.chart_smooth a).spatial ht).differentiable (by simp) (v,y)).hasFDerivAt
    have h₂ := h₁.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) v y)
    rw [hY]
    exact DFunLike.congr_fun h₂.fderiv w
  rw [hY]
  refine congrArg (fun J => (volume.withDensity J).map fun y : R₂ => B.chart a (t,(v,y))) ?_
  funext y
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
  ext i k
  rw [← hY,areaMatrix_apply,hd,hd]
  exact congrArg (fun x => B.slab.slice (t,x) _ _) (he (v,y))

end Charts
end BufferSlab
end Curvature.Optical.Buffer
