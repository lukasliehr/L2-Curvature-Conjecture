import Curvature.Optical.Buffer.Angular.Prefix
import Curvature.Optical.Buffer.LabelDensity
import Curvature.Optical.Buffer.Original
import Curvature.Optical.InitialCap.Slopes
import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# Initial sections of the buffer and the angular cap test

For the initial value in `st:fd115-1:normal-derivatives`. A level that is a global graph over the
plane orthogonal to its direction and also a level of a global chart is a level of a second global
chart whose restriction to the level is the graph. Its area as a graph is therefore the area `dA_t`
of the slab. The physical normal and the projected Hessian `C₀` of the cap are the ones of the
buffer at time zero. The graph chart of the sharp prefix shows that every level of `u(0,·,ω)` is a
global graph, so the cap test bounds `C_G(0)` on every section in `|x| < r₀`.
-/

open Filter MeasureTheory Metric Module Set Matrix Manifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open Initial.CapArea (frame project)
open Initial.Inversion (Seed)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Coarea (RegularLevel)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace InitialCap.Section

variable {u : Seed} {w : Sphere} {v : ℝ} (T : Section u w v)

/-- The labels of the orthogonal projection along the direction. -/
def drop (x : Ambient) : Plane := T.L.symm (project w x)

theorem drop_smooth : ContDiff ℝ ∞ T.drop :=
  T.L.symm.toContinuousLinearEquiv.contDiff.comp (project w).contDiff

theorem drop_X (y : Plane) : T.drop (T.X y) = y := by
  have h : project w (T.X y) = T.L y := by
    refine Subtype.ext ?_
    change T.X y - ⟪w.val,T.X y⟫ • w.val = (T.L y).val
    rw [T.X_eq,inner_add_right,real_inner_smul_right,plane_inner,sphere_inner,zero_add,mul_one,
      add_sub_cancel_right]
  rw [drop,h,T.L.symm_apply_apply]

theorem X_drop {x : Ambient} (hx : u (x,w) = v) : T.X (T.drop x) = x := by
  have hm : x ∈ Initial.EntireGraph.P T.Q T.f := by
    rw [T.level]
    exact hx
  obtain ⟨y,rfl⟩ := hm
  exact congrArg T.X (T.drop_X y)

variable (e : (ℝ × Plane) ≃ₘ[ℝ] Ambient) (he : ∀ z, u (e z,w) = z.1)

include he in
theorem chart_level (y : Plane) : e (v,(e.symm (T.X y)).2) = T.X y := by
  have h : (e.symm (T.X y)).1 = v := by
    rw [← he,e.apply_symm_apply,T.X_level]
  exact (congrArg (fun s : ℝ => e (s,(e.symm (T.X y)).2)) h.symm).trans (e.apply_symm_apply _)

/-- The global chart with the same first coordinate whose level is the given graph. -/
def graphChart : (ℝ × Plane) ≃ₘ[ℝ] Ambient where
  toFun z := e (z.1,(e.symm (T.X z.2)).2)
  invFun x := ((e.symm x).1,T.drop (e (v,(e.symm x).2)))
  left_inv z := by
    change ((e.symm (e (z.1,(e.symm (T.X z.2)).2))).1,
      T.drop (e (v,(e.symm (e (z.1,(e.symm (T.X z.2)).2))).2))) = z
    rw [e.symm_apply_apply,T.chart_level e he,T.drop_X]
  right_inv x := by
    change e ((e.symm x).1,(e.symm (T.X (T.drop (e (v,(e.symm x).2))))).2) = x
    rw [T.X_drop (he _),e.symm_apply_apply]
    exact e.apply_symm_apply x
  contMDiff_toFun := (e.contMDiff.contDiff.comp (contDiff_fst.prodMk
    (contDiff_snd.comp (e.symm.contMDiff.contDiff.comp (T.X_smooth.comp contDiff_snd))))).contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ e.symm := e.symm.contMDiff.contDiff
    exact ((contDiff_fst.comp h).prodMk (T.drop_smooth.comp (e.contMDiff.contDiff.comp
      (contDiff_const.prodMk (contDiff_snd.comp h))))).contMDiff

include he in
/-- The area of a level as a graph is its induced area. -/
theorem area_level {G : Field} {g : BilinearField 𝓘(ℝ,Ambient) Ambient}
    (hg : ∀ x, g x = form (G x)) {f : Ambient → ℝ} (hf : ∀ x, f x = u (x,w))
    (h : RegularLevel g univ f) : T.area G = (h.area v).map Subtype.val := by
  have hc (z : ℝ × Plane) : f (T.graphChart e he z) = z.1 := (hf _).trans (he _)
  rw [Buffer.level_area h (T.graphChart e he) hc v]
  have hY : (fun y : Plane => T.graphChart e he (v,y)) = T.X := funext (T.chart_level e he)
  rw [hY]
  refine congrArg (fun J => (volume.withDensity J).map T.X) (funext fun y => ?_)
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
  refine Matrix.ext fun i j => ?_
  rw [Buffer.areaMatrix_apply,hg,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  exact T.gamma_apply G y i j

end InitialCap.Section

namespace InitialCap

open Initial.EntireGraph (height height_smooth mem_graph)

/-- The orthogonal matrix with the columns `a₀`, `a₁` and the direction. -/
theorem axes_matrix {w : Sphere} (a : Bootstrap.Axes w) : ∃ Q : Mat 3, Qᵀ * Q = 1 ∧
    euclideanOperator Q (axis 2) = w.val ∧
      ∀ (x : Ambient) (i : Fin 2), Initial.EntireGraph.foot Q x i = ⟪x,a.a i⟫ := by
  have h₁ : ⟪w.val,w.val⟫ = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have hn (i : Fin 2) : ⟪w.val,a.a i⟫ = (0:ℝ) := (real_inner_comm _ _).trans (a.normal i)
  let c : Fin 3 → Ambient := ![a.a 0,a.a 1,w.val]
  have hc (i j : Fin 3) : ⟪c i,c j⟫ = if i = j then (1:ℝ) else 0 := by
    fin_cases i <;> fin_cases j
    · exact a.ortho 0 0
    · exact a.ortho 0 1
    · exact a.normal 0
    · exact a.ortho 1 0
    · exact a.ortho 1 1
    · exact a.normal 1
    · exact hn 0
    · exact hn 1
    · exact h₁
  refine ⟨Matrix.of fun i j => c j i,Matrix.ext fun i j => ?_,?_,fun x i => ?_⟩
  · have h := hc j i
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply,Matrix.of_apply]
    simpa only [RCLike.inner_apply,conj_trivial,eq_comm (a := j)] using h
  · rw [euclideanOperator_apply]
    ext i
    simp [axis,Matrix.mulVec_single,Matrix.col,c]
  · have h : c i.castSucc = a.a i := by fin_cases i <;> rfl
    rw [← h,PiLp.inner_apply]
    change ∑ j, c i.castSucc j * x j = _
    exact Finset.sum_congr rfl fun j _ => rfl

/-- A level at time zero of a branch of the sharp prefix is a global graph. -/
theorem graph_section {K₀ s : ℝ} {σ : Angular.Frequency.Sign} {w : Sphere}
    (B : Bootstrap.Branch K₀ s σ w) {u : Seed} (hB : ∀ x, B.u (0,x) = u (x,w))
    (hr : ∀ x, Dx u w x ≠ 0) (v : ℝ) : Nonempty (Section u w v) := by
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr B.time.1.le
  obtain ⟨Q,hQ,hv,hfoot⟩ := axes_matrix B.axes
  have hσ : σ.val * σ.val = 1 := by rcases σ.property with h | h <;> rw [h] <;> norm_num
  have hu (r : ℝ × Plane) : u (B.x (0,r),w) = σ.val * r.1 := by
    rw [← hB,Bootstrap.Branch.u,B.phase 0 hz]
  have hf (r : ℝ × Plane) : Initial.EntireGraph.foot Q (B.x (0,r)) = r.2 := by
    ext i
    exact (hfoot _ i).trans (B.graph r.1 r.2 i)
  refine ⟨⟨Q,hQ,hv,fun y => height Q (B.x (0,(σ.val * v,y))),?_,?_,fun x _ => hr x⟩⟩
  · exact (height_smooth Q).comp ((B.slice_smooth hz).comp (contDiff_const.prodMk contDiff_id))
  · ext x
    rw [mem_graph hQ]
    constructor
    · intro h
      have he : B.x (0,(σ.val * v,Initial.EntireGraph.foot Q x)) = x := by
        rw [← Initial.EntireGraph.project hQ (B.x (0,(σ.val * v,Initial.EntireGraph.foot Q x))),
          ← h,hf,Initial.EntireGraph.project hQ]
      change u (x,w) = v
      rw [← he,hu,← mul_assoc,hσ,one_mul]
    · intro hx
      obtain ⟨r,rfl⟩ := (B.slice_bijective hz).2 x
      have h₁ : σ.val * v = r.1 := by
        rw [← show u (B.x (0,r),w) = v from hx,hu,← mul_assoc,hσ,one_mul]
      change height Q (B.x (0,r)) = height Q (B.x (0,(σ.val * v,
        Initial.EntireGraph.foot Q (B.x (0,r)))))
      rw [hf,h₁]

end InitialCap

namespace Buffer

open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (dx dx_ne_zero grad_unique length₂ length₂_basis normalC projN)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {C : InitialCap.Slice}
    (hg : ∀ x, coefMatrix (B.slab.slice (0,x)) = C.g x)
    (hu : ∀ (x : Space) (θ : Sphere), B.u (0,x,θ) = C.u (x,θ))

include hg in
theorem start_form (x : Space) : B.slab.slice (0,x) = form (C.g x) := by
  rw [← hg x]
  exact (form_coef _).symm

include hu in
theorem start_dx (θ : Sphere) (x : Space) : dx B.phase (0,x) θ = Dx C.u θ x := by
  rw [dx,mvfderiv,mfderiv_eq_fderiv]
  exact congrArg (fun f : Space → ℝ => fderiv ℝ f x) (funext fun y => hu y θ)

include B in
theorem start_mem : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le

include hu in
theorem start_regular (θ : Sphere) (x : Space) : Dx C.u θ x ≠ 0 := by
  rw [← B.start_dx hu]
  exact dx_ne_zero B.phase (p := (0,x)) B.start_mem (mem_univ θ)

include hg hu in
/-- The unit normal of the cap is the normal of the buffer at time zero. -/
theorem start_normal (θ : Sphere) (x : Space) : C.N θ x = PhaseSlab.normal B.phase (0,x) θ := by
  have h₀ : ((0:ℝ),x).1 ∈ Icc 0 S := B.start_mem
  have hG : (C.phys θ).grad (C.phase θ) x = B.phase.gradU (0,x) θ := by
    refine grad_unique B.phase h₀ fun v => ?_
    rw [B.start_form hg,B.start_dx hu]
    exact (C.phys θ).gradient_pair (B.start_regular hu θ x) (C.phase θ) v
  have hb : C.b θ x = B.phase.b (0,x) θ := by
    change (√(form (C.g x) ((C.phys θ).grad (C.phase θ) x) ((C.phys θ).grad (C.phase θ) x)))⁻¹ = _
    rw [hG,← B.start_form hg]
    exact congrArg (·⁻¹) (B.phase.rate_eq h₀ (mem_univ θ)).symm
  change -(C.b θ x • (C.phys θ).grad (C.phase θ) x) = _
  rw [hG,hb]
  rfl

include hg hu in
theorem start_proj (θ : Sphere) (x : Space) : C.proj θ x = projN B.phase (0,x) θ := by
  refine ContinuousLinearMap.ext fun v => ?_
  change v - form (C.g x) (C.N θ x) v • C.N θ x =
    v - B.slab.slice (0,x) v (PhaseSlab.normal B.phase (0,x) θ) • PhaseSlab.normal B.phase (0,x) θ
  rw [B.start_normal hg hu,← B.start_form hg]
  exact congrArg (fun a : ℝ => v - a • PhaseSlab.normal B.phase (0,x) θ)
    ((B.slab.riemannian 0 B.start_mem).symm x _ _)

include hg hu in
/-- `|C₀|` is the length of `C_G` at time zero. -/
theorem start_length (θ : Sphere) (x : Space) : C.angularLength θ x =
    length₂ (B.slab.slice (0,x)) (normalC B.phase (0,x) θ) := by
  have hN : (fun z => C.N z x) = fun z => PhaseSlab.normal B.phase (0,x) z :=
    funext fun z => B.start_normal hg hu z x
  rw [length₂_basis _ _ (frame θ)]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have hd : C.angularDefect θ x (frame θ i) (frame θ j) =
      normalC B.phase (0,x) θ (frame θ i) (frame θ j) := by
    change C.proj θ x (Initial.AngularChain.H (fun z => C.N z x) θ (frame θ i) (frame θ j)) = _
    rw [hN,B.start_proj hg hu]
    rfl
  rw [hd]
  change √(form (C.g x) _ _)^2 = _
  rw [← B.start_form hg,Real.sq_sqrt (PhaseSlab.slice_nonneg (p := (0,x)) B.start_mem _)]

include hg hu in
/-- The area of a graph section of the cap is the area `dA_0` of the buffer. -/
theorem start_area {A : ℝ} (hB : B.Charts A) {θ : Sphere} (a : NormalizedPhase.AngularBasis θ)
    {v : ℝ} (T : InitialCap.Section C.u θ v) :
    T.area C.g = PhaseSlab.sectionArea B.phase 0 v θ := by
  obtain ⟨e,he,-⟩ := NormalizedPhase.cut_slice a (hB.slices θ) B.start_mem
  have hu' (z : ℝ × Plane) : C.u (e z,θ) = z.1 := by
    rw [he,← hu]
    exact hB.u_chart a B.start_mem z
  rw [PhaseSlab.sectionArea_eq B.phase B.start_mem (mem_univ θ)]
  exact T.area_level e hu' (B.start_form hg) (fun x => hu x θ) _

end BufferSlab

namespace AngularPrefix

open Initial.StripSelection (Frame)
open InitialCap (seedSlice)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η)

theorem start_section (θ : Sphere) (v : ℝ) : Nonempty (InitialCap.Section
    (seedSlice P.seed D.buffer.cap D.buffer.cap_size Frame.standard).u θ v) := by
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.time.1.le
  refine InitialCap.graph_section ((D.sharp.positive D.time.1).branch NormalData.minus θ)
    (fun x => ?_) (D.buffer.start_regular D.buffer.seed₀ θ) v
  rw [D.sharpPhase _ _ 0 hz,(D.phases 0 hz x θ).1]
  exact D.buffer.seed₀ x θ

/-- `C_G` at time zero is bounded by the size of the cap on every section in `|x| < r₀`. -/
theorem start_normalC (θ : Sphere) (v : ℝ) :
    eLpNorm (fun x => length₂ (D.buffer.slab.slice (0,x)) (normalC D.buffer.phase (0,x) θ)) 2
      ((PhaseSlab.sectionArea D.buffer.phase 0 v θ).restrict (ball 0 P.capRadius)) ≤
      ENNReal.ofReal (P.capCost * η) := by
  obtain ⟨T⟩ := D.start_section θ v
  have h := D.angularTest θ v T
  rw [InitialCap.Section.two,D.buffer.start_area D.buffer.metric₀ D.buffer.seed₀ D.buffer.charts
    (PhaseSlab.planeBasis θ) T,
    funext (D.buffer.start_length D.buffer.metric₀ D.buffer.seed₀ θ)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (D.capSize.trans (min_le_right _ _)) P.cost_pos.le))

end AngularPrefix
end Buffer
end Curvature.Optical
