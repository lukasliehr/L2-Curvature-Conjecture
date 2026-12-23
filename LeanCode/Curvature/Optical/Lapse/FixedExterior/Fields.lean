import Curvature.Alignment.MatrixRoots
import Curvature.Exterior.LapseEquation.Coordinate
import Curvature.Optical.Buffer.Product
import Curvature.Optical.Lapse.FixedExterior.LocalWave
import Curvature.Optical.Lapse.FixedExterior.Shells

/-!
# The optical fields in the fixed exterior chart

Input for `st:lapse:fixed-exterior:bound`. For a phase with `Tu = |∇u| > 0` in one chart the
lapse `b`, the wave operator `□u` and the components of `N = -b∇u` in the frame
`e_i = ∑_j (g^{-1/2})_{ji} ∂_j` are jointly smooth in the point and the angle. In coordinates
`g(N,·) = -b D_x u`, so the components are finite products of smooth fields.
-/

open Filter Set Module Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region
open SlabCalculus hiding first
open Angular (Space Sphere)
open Atlas (differential differential_symm_apply)
open Buffer (coefMatrix)
open Chart (Form)
open ClosedData (coords)
open Initial.Continuity (frame invRoot)
open Slab (side coord)

section Matrix
open scoped Matrix.Norms.Frobenius

/-- The frame of the inverse square root depends smoothly on the form. -/
theorem frame_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    {F : V → Form Space} (hF : ContDiffOn ℝ ∞ F K)
    (hp : ∀ v ∈ K, (coefMatrix (F v)).PosDef) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun v => frame (coefMatrix (F v)) i) K := by
  let L : Form Space →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := coefMatrix
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : ContDiffOn ℝ ∞ (fun v => coefMatrix (F v)) K :=
    (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn hF
  have h2 : ContDiffOn ℝ ∞ (fun v => invRoot (coefMatrix (F v))) K :=
    (Alignment.MatrixRoots.field_smooth h1 hp).2
  let R : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Space :=
    { toFun := fun A => euclideanOperator A (Sobolev.axis i)
      map_add' := fun A B => by
        rw [euclideanOperator_apply,Matrix.add_mulVec]
        rfl
      map_smul' := fun c A => by
        rw [euclideanOperator_apply,Matrix.smul_mulVec]
        rfl }
  exact (LinearMap.toContinuousLinearMap R).contDiff.comp_contDiffOn h2

end Matrix

section Definitions
variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    (D : NormalSlab J Space M) (χ : OpenPartialHomeomorph M Space) (u : ℝ × M × Sphere → ℝ)

/-- The point of the slab with given coordinates. -/
def base (z : ℝ × Space) : ℝ × M := (z.1,χ.symm z.2)

/-- The phase at a fixed angle. -/
def atAngle (θ : Sphere) (q : ℝ × M) : ℝ := u (q.1,q.2,θ)

/-- The optical lapse `b = (Tu)⁻¹`, which is `|∇u|⁻¹` by the phase equation. -/
def opticalLapse (p : ℝ × M) (θ : Sphere) : ℝ := (D.rate p (atAngle u θ))⁻¹

/-- The unit normal `N = -b∇u` of the level sets in a slice. -/
def opticalNormal (p : ℝ × M) (θ : Sphere) : ℝ × Space :=
  (0,-(opticalLapse D u p θ • D.grad p (atAngle u θ)))

/-- The exterior orthonormal frame `e_i = ∑_j (g^{-1/2})_{ji} ∂_j`. -/
def exteriorFrame (p : ℝ × M) (i : Fin 3) : Space :=
  mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ.symm (χ p.2)
    (frame (coefMatrix (D.spatialIn χ (coords χ p))) i)

/-- The component `g(N,e_i)` of the normal. -/
def normalComponent (i : Fin 3) (p : ℝ × M) (θ : Sphere) : ℝ :=
  D.h p.1 p.2 (opticalNormal D u p θ).2 (exteriorFrame D χ p i)

/-- The phase remainder `ρ(t,x,ω) = u(t,x,ω) - t - x·ω` in the coordinates of the chart. -/
def remainder (z : ℝ × Space) (θ : Sphere) : ℝ := u (z.1,χ.symm z.2,θ) - z.1 - ⟪z.2,θ.val⟫

/-- A phase on the exterior chart `{|x| > R₀}`, smooth up to the time faces, with
`Tu = |∇u| > 0`. The values of `u` off the chart are not used. -/
structure ExteriorPhase (R₀ : ℝ) : Prop where
  chart : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ M
  range : χ.target = outside R₀
  smooth : JointOn (region J χ) fun z => u (z.1.1,χ.symm z.1.2,z.2)
  equation : ∀ p : ℝ × M, p.1 ∈ J.carrier → p.2 ∈ χ.source → ∀ θ,
    D.rate p (atAngle u θ) = D.length p (D.grad p (atAngle u θ))
  positive : ∀ p : ℝ × M, p.1 ∈ J.carrier → p.2 ∈ χ.source → ∀ θ, 0 < D.rate p (atAngle u θ)

end Definitions

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {D : NormalSlab J Space M} {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ}
    {R₀ : ℝ} {z : ℝ × Space} {p : ℝ × M} {θ : Sphere}

omit [ChartedSpace Space M] in
theorem coords_base (hz : z ∈ region J χ) : coords χ (base χ z) = z :=
  Prod.ext rfl (χ.right_inv hz.2)

omit [ChartedSpace Space M] in
theorem base_coords (hx : p.2 ∈ χ.source) : base χ (coords χ p) = p := Prod.ext rfl (χ.left_inv hx)

omit [ChartedSpace Space M] in
theorem coords_region (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) : coords χ p ∈ region J χ :=
  ⟨hp,χ.map_source hx⟩

/-- The matrix of the slice metric is positive definite. -/
theorem gram_definite (hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ M) (hz : z ∈ region J χ) :
    (coefMatrix (D.spatialIn χ z)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (IsSymm.ext fun _ _ => D.spatialIn_symm hz hχ _ _)) fun v hv => ?_
  rw [star_trivial,← NormalData.bilinear_eq (coefMatrix (D.spatialIn χ z)) (WithLp.toLp 2 v)
    (WithLp.toLp 2 v),← NormalizedPhase.form_apply,Buffer.form_coef]
  exact D.spatialIn_pos hz hχ _ fun h => hv (congrArg WithLp.ofLp h)

namespace ExteriorPhase
variable (P : ExteriorPhase D χ u R₀)
include P

/-- The differential of the phase in the chart. -/
theorem slope : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,z.2)) (region J χ) z.1 :=
  P.smooth.within region_unique

theorem differentiable (hz : z ∈ region J χ) (θ : Sphere) :
    DifferentiableWithinAt ℝ (coord χ (atAngle u θ)) (side J.carrier Space) z := by
  have h : DifferentiableWithinAt ℝ (coord χ (atAngle u θ)) (region J χ) z :=
    (P.smooth.at_angle θ).differentiableOn (by simp) z hz
  rw [region_eq] at h
  exact (differentiableWithinAt_inter
    ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,hz.2⟩)).mp h

/-- The derivative `Tu` in the chart. -/
theorem rate_eq (hz : z ∈ region J χ) (θ : Sphere) : D.rate (base χ z) (atAngle u θ) =
    fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,θ)) (region J χ) z (D.TIn χ z) := by
  have hc := coords_base hz
  have h := D.rate_chart (p := base χ z) (f := atAngle u θ) hz.1 (χ.map_target hz.2)
    (hc.symm ▸ P.differentiable hz θ)
  rw [hc,← fderivWithin_region hz] at h
  exact h.symm

theorem lapse_pos (hz : z ∈ region J χ) (θ : Sphere) : 0 < opticalLapse D u (base χ z) θ :=
  inv_pos.mpr (P.positive _ hz.1 (χ.map_target hz.2) θ)

/-- The optical lapse is `|∇u|⁻¹`. -/
theorem lapse_eq (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (θ : Sphere) :
    opticalLapse D u p θ = (D.length p (D.grad p (atAngle u θ)))⁻¹ :=
  congrArg _ (P.equation p hp hx θ)

theorem lapse_joint : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    opticalLapse D u (base χ z.1) z.2 := by
  have hn : ContDiffOn ℝ ∞ (D.lapseIn χ) (region J χ) := fun y hy =>
    (D.smooth_lapseIn hy P.chart).mono fun _ hw => ⟨hw.1,mem_univ _⟩
  have hT : ContDiffOn ℝ ∞ (D.TIn χ) (region J χ) :=
    (hn.inv fun y hy => (D.lapseIn_pos hy).ne').prodMk contDiffOn_const
  refine (((P.slope.apply (jointOn_base hT)).inv fun y hy θ => ?_)).congr fun y hy θ => ?_
  · rw [← P.rate_eq hy θ]
    exact (P.positive _ hy.1 (χ.map_target hy.2) θ).ne'
  · exact congrArg _ (P.rate_eq hy θ)

variable [IsManifold 𝓘(ℝ,Space) ∞ M]

/-- The pairing of a slice vector with the gradient, `g(∇u,w) = D_x u(dχ w)`. -/
theorem grad_eq (hz : z ∈ region J χ) (θ : Sphere) (w : Space) :
    D.h z.1 (χ.symm z.2) (D.grad (base χ z) (atAngle u θ))
        ((differential P.chart (χ.map_target hz.2)).symm w) =
      fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,θ)) (region J χ) z (0,w) := by
  have hc := coords_base hz
  have h := D.grad_chart (p := base χ z) (f := atAngle u θ) P.chart hz.1 (χ.map_target hz.2)
    (hc.symm ▸ P.differentiable hz θ)
  rw [hc,← fderivWithin_region hz] at h
  have h1 := D.spatialIn_apply hz P.chart
    (differential P.chart (χ.map_target hz.2) (D.grad (base χ z) (atAngle u θ))) w
  rw [ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [← h1]
  erw [h]
  exact congrArg (fun L : Space →L[ℝ] ℝ => L w)
    ((D.spatialIn_invertible hz P.chart).self_apply_inverse _)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The coordinates of the frame vector `e_i`. -/
theorem frame_eq (hz : z ∈ region J χ) (i : Fin 3) : exteriorFrame D χ (base χ z) i =
    (differential P.chart (χ.map_target hz.2)).symm (frame (coefMatrix (D.spatialIn χ z)) i) := by
  rw [exteriorFrame,coords_base hz]
  rfl

theorem component_eq (hz : z ∈ region J χ) (i : Fin 3) (θ : Sphere) :
    normalComponent D χ u i (base χ z) θ = -(opticalLapse D u (base χ z) θ *
      fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,θ)) (region J χ) z
        (0,frame (coefMatrix (D.spatialIn χ z)) i)) := by
  have h (B : Form Space) (b : ℝ) (v w : Space) : B (-(b • v)) w = -(b * B v w) := by
    rw [map_neg,map_smul]
    rfl
  rw [← P.grad_eq hz θ,normalComponent,P.frame_eq hz]
  exact h (D.h z.1 (χ.symm z.2)) _ _ _

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem frame_joint (i : Fin 3) : ContDiffOn ℝ ∞
    (fun z => frame (coefMatrix (D.spatialIn χ z)) i) (region J χ) :=
  frame_smooth (fun _ hy => (D.smooth_spatialIn hy P.chart).mono fun _ hw => ⟨hw.1,mem_univ _⟩)
    (fun _ hy => gram_definite P.chart hy) i

theorem component_joint (i : Fin 3) : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    normalComponent D χ u i (base χ z.1) z.2 := by
  have hv : ContDiffOn ℝ ∞ (fun z => ((0:ℝ),frame (coefMatrix (D.spatialIn χ z)) i))
      (region J χ) := contDiffOn_const.prodMk (P.frame_joint i)
  exact (P.lapse_joint.mul (P.slope.apply (jointOn_base hv))).neg.congr fun y hy θ =>
    P.component_eq hy i θ

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem remainder_joint : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    remainder χ u z.1 z.2 := by
  have h1 : JointOn (region J χ) fun z : (ℝ × Space) × Sphere => ⟪z.1.2,z.2.val⟫ :=
    jointOn_restrict (H := fun z : (ℝ × Space) × Space => ⟪z.1.2,z.2⟫)
      ((contDiff_snd.comp contDiff_fst).inner ℝ contDiff_snd).contDiffOn
  exact (P.smooth.sub (jointOn_base contDiffOn_fst)).sub h1

theorem wave_joint [T2Space M] : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    box D (atAngle u z.2) (base χ z.1) := box_joint D P.chart P.smooth

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
