import Curvature.Dispersive.Rays.Operators
import Curvature.Optical.AngularGeometry.Contract
import Curvature.Optical.AngularGeometry.CurvatureDual
import Curvature.Optical.PhaseSlab.Regular

/-!
# Joint smoothness of the derived screen fields

For Definition `st:fd152-3:fields`. Evaluations, derivatives and traces of jointly smooth fields are
jointly smooth in the point and the angle, up to the included caps. The trace is computed in a
screen frame, which corresponds under a chart. On the model space the coordinate vectors are smooth
fields, so that all Cartesian entries are smooth functions.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Dispersive.Rays

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase
open Optical.ClosedData (coords)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A} {r : ℕ}
    {ψ : OpenPartialHomeomorph A G}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

theorem joint_eval {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} {Y : Fin r → ℝ × M → A → ℝ × E}
    (hT : P.JointTensor T) (hY : ∀ i, P.JointVector (Y i)) :
    P.JointFunction (fun p θ => T p θ fun i => Y i p θ) := fun χ hχ ψ hψ => by
  refine (Patch.Smooth.eval (hT χ hχ ψ hψ) fun i => hY i χ hχ ψ hψ).congr fun q hq => ?_
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  simp only [functionIn,tensorIn,vectorIn,base_coords hx,ψ.left_inv hθ.1,pull_apply,
    inverse_frame hχ hx]

theorem joint_diff {f : ℝ × M → A → F} {X : ℝ × M → A → ℝ × E} (hf : P.JointFunction f)
    (hX : P.JointVector X) : P.JointFunction (fun p θ => diff J (fun q => f q θ) p (X p θ)) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hf.comp hψ hθ).diff hθ (hX.comp hψ hθ)⟩

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- A number as a tensor of rank zero. -/
def scalar (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) : V [×0]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.uncurry0 ℝ V c

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem joint_scalar {f : ℝ × M → A → ℝ} (hf : P.JointFunction f) :
    P.JointTensor (fun p θ => scalar (ℝ × E) (f p θ)) := fun χ hχ ψ hψ =>
  Patch.Smooth.clm (continuousMultilinearCurryFin0 ℝ (ℝ × E)
    ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap (hf χ hχ ψ hψ)

/-! ### Vector fields -/

theorem joint_proj {X : ℝ × M → A → ℝ × E} (hX : P.JointVector X) :
    P.JointVector (fun p θ => P.proj p θ (X p θ)) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hX.comp hψ hθ).proj hθ⟩

theorem joint_T : P.JointVector (fun p _ => D.T p) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_T hψ hθ⟩

theorem joint_N : P.JointVector P.N := .of fun _ hψ => ⟨_,fun _ hθ => comp_N hψ hθ⟩

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem joint_L : P.JointVector P.L := .of fun _ hψ => ⟨_,fun _ hθ => comp_L hψ hθ⟩

theorem joint_B : P.JointVector P.B := .of fun _ hψ => ⟨_,fun _ hθ => comp_B hψ hθ⟩

/-! ### Derivatives of screen tensors -/

theorem joint_DP {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} {X : ℝ × M → A → ℝ × E}
    (hT : P.JointTensor T) (hX : P.JointVector X) :
    P.JointTensor (fun p θ => P.DP θ (fun q => T q θ) p (X p θ)) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hT.comp hψ hθ).DP hθ (hX.comp hψ hθ)⟩

theorem joint_nablaL {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.JointTensor T) :
    P.JointTensor (fun p θ => nablaL P θ (fun q => T q θ) p) := joint_DP hT joint_L

/-- The derivative `∇_P F` in the chart calculus. -/
private def nablaIn {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (Q : LocalOptics V Θ) (T : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) :
    V [×(r+1)]→L[ℝ] ℝ :=
  (((ContinuousMultilinearMap.compContinuousLinearMapL fun _ : Fin r => Q.proj q).comp
    (Q.covT (Q.bar T) q)).comp (Q.proj q)).uncurryLeft

private theorem smooth_nablaIn {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {Q : LocalOptics V Θ}
    {T : V × Θ → V [×r]→L[ℝ] ℝ} (hT : Q.Smooth T) : Q.Smooth (nablaIn Q T) := by
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin r => V) (fun _ : Fin r => V) ℝ
  have hC := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin r => V →L[ℝ] V)
    (F := (V [×r]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ) C
  have h : ContDiff ℝ ∞ (fun B : V →L[ℝ] V => C (fun _ => B)) :=
    hC.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have h₁ : Q.Smooth (Q.covT (Q.bar T)) := LocalMetric.smooth_covT (P := Q.toLocalMetric)
    (Patch.Smooth.pull LocalOptics.smooth_proj hT)
  exact Patch.Smooth.clm (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => V)
    ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (((Patch.Smooth.map h LocalOptics.smooth_proj).comp h₁).comp LocalOptics.smooth_proj)

private theorem nablaIn_apply {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (Q : LocalOptics V Θ) (T : V × Θ → V [×r]→L[ℝ] ℝ)
    (q : V × Θ) (m : Fin (r+1) → V) :
    nablaIn Q T q m = Q.DP T q (Q.proj q (m 0)) (Fin.tail m) := rfl

/-- The derivative `∇_P F` of a jointly smooth tensor is jointly smooth. -/
theorem joint_nablaP {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.JointTensor T) :
    P.JointTensor (fun p θ => nablaP P θ (fun q => T q θ) p) :=
  .of fun ψ hψ => ⟨fun χ hχ => nablaIn (P.optics hχ hψ) (tensorIn χ ψ T),fun θ hθ =>
    ⟨fun χ hχ => smooth_nablaIn (hT χ hχ ψ hψ),fun χ hχ p hp hx => by
      ext m
      rw [← Fin.cons_self_tail m,nablaP_apply,(hT.comp hψ hθ).DP_value hθ hχ hp hx,pull_apply,
        pull_apply,nablaIn_apply]
      have h : frame χ p (P.proj p θ (m 0)) =
          (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)) :=
        (P.jet_chart hχ hψ hp hx hθ).proj (m 0)
      rw [h]
      rfl⟩⟩

/-! ### The coefficients -/

theorem joint_chi : P.JointTensor (fun p θ => two (P.jet p θ).chi) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_chi hψ hθ⟩

theorem joint_zeta : P.JointTensor (fun p θ => one (P.jet p θ).zeta) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_zeta hψ hθ⟩

theorem joint_kappaBar : P.JointTensor (fun p θ => one (P.jet p θ).U) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_U hψ hθ⟩

theorem joint_d : P.JointFunction (fun p θ => (P.jet p θ).d) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_d hψ hθ⟩

theorem joint_nu : P.JointFunction (fun p θ => (P.jet p θ).nu) :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_nu hψ hθ⟩

/-- The trace is the trace in every product chart. -/
theorem comp_tau (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hθ : θ ∈ ψ.source ∩ O) :
    P.Scalar hψ θ (fun p => tau P p θ) (fun _ hχ q =>
      trace ((P.optics hχ hψ).g q.1) ((P.optics hχ hψ).jet q).chi) where
  smooth χ hχ := Patch.Smooth.sum fun _ _ => ((LocalOptics.smooth_chi (P := P.optics hχ hψ)).at
    _).apply ((Patch.Smooth.lift (P.optics hχ hψ).toLocalMetric.smooth_inverse).at _)
  value χ hχ p hp hx := by
    have hR := P.jet_chart hχ hψ hp hx hθ
    have hl := LocalOptics.laws (P.mem_optics hχ hψ hp hx hθ)
    obtain ⟨e,he⟩ := exists_frame P hp hθ.2
    have hf (Z : ℝ × E) : frame χ p ((frame χ p).inverse Z) = Z := frame_inverse hχ hx Z
    have h : trace ((P.optics hχ hψ).g (coords χ p)) ((P.optics hχ hψ).jet (coords χ p,ψ θ)).chi =
        ∑ B, ((P.optics hχ hψ).jet (coords χ p,ψ θ)).chi (frame χ p (e B)) (frame χ p (e B)) :=
      trace_eq (g := ((P.optics hχ hψ).jet (coords χ p,ψ θ)).g) hl.invertible hl.symm
        (Q := ((P.optics hχ hψ).jet (coords χ p,ψ θ)).proj) (e := fun B => frame χ p (e B))
        (fun X => by
          have h₁ := congrArg (frame χ p) (he.proj hp hθ.2 ((frame χ p).inverse X))
          rw [map_sum] at h₁
          have h₂ := hR.proj ((frame χ p).inverse X)
          rw [hf] at h₂
          refine h₂.symm.trans (h₁.trans (Finset.sum_congr rfl fun B _ => ?_))
          rw [map_smul]
          have h₃ := hR.g ((frame χ p).inverse X) (e B)
          rw [hf] at h₃
          exact congrArg (· • frame χ p (e B)) h₃) hl.chi_proj_left
    rw [he.tau hp hθ.2,h]
    exact Finset.sum_congr rfl fun B _ => hR.chi (e B) (e B)

theorem joint_tau : P.JointFunction (tau P) := .of fun _ hψ => ⟨_,fun _ hθ => comp_tau hψ hθ⟩

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The covariant curvature in jointly smooth fields. -/
theorem joint_four {X Y Z U : ℝ × M → A → ℝ × E} (hX : P.JointVector X) (hY : P.JointVector Y)
    (hZ : P.JointVector Z) (hU : P.JointVector U) :
    P.JointFunction (fun p θ => D.four p (X p θ) (Y p θ) (Z p θ) (U p θ)) := fun χ hχ ψ hψ => by
  refine (LocalOptics.smooth_four (hX χ hχ ψ hψ) (hY χ hχ ψ hψ) (hZ χ hχ ψ hψ)
    (hU χ hχ ψ hψ)).congr fun q hq => ?_
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  simp only [functionIn,vectorIn,base_coords hx,ψ.left_inv hθ.1]
  exact (four_optics hψ hχ hp hx _ _ _ _).symm

/-- The section differential of a jointly smooth function. -/
theorem joint_gradP {f : ℝ × M → A → ℝ} (hf : P.JointFunction f) :
    P.JointTensor (fun p θ => one (P.gradP θ (fun q => f q θ) p)) :=
  .of fun ψ hψ => ⟨fun χ hχ q => one ((P.optics hχ hψ).gradP (functionIn χ ψ f) q),fun θ hθ =>
    ⟨fun χ hχ => (LocalOptics.screen_gradP (hf χ hχ ψ hψ)).smooth,fun χ hχ p hp hx => by
      ext m
      have h := (hf.comp hψ hθ).diff_value hθ hχ hp hx (P.proj p θ (m 0))
      have h' : frame χ p (P.proj p θ (m 0)) =
          (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)) :=
        (P.jet_chart hχ hψ hp hx hθ).proj (m 0)
      rw [h'] at h
      exact h⟩⟩

theorem joint_dTau : P.JointTensor (fun p θ => one (dTau P p θ)) := joint_gradP joint_tau

theorem joint_mu : P.JointFunction (mu P) := fun χ hχ ψ hψ =>
  Patch.Smooth.sub (joint_diff joint_tau joint_B χ hχ ψ hψ)
    ((joint_nu χ hχ ψ hψ).mul (joint_tau χ hχ ψ hψ))

theorem joint_Bb : P.JointFunction (Bb P) := joint_diff joint_b joint_B

theorem joint_betaBar : P.JointTensor (fun p θ => one (betaBar P p θ)) :=
  .of fun ψ hψ => ⟨fun χ hχ q => one ((1/2 : ℝ) • (((P.optics hχ hψ).g q.1).flip
      ((P.optics hχ hψ).B q)).comp ((((P.optics hχ hψ).Rop q.1).flip
        ((P.optics hχ hψ).B q)).flip ((P.optics hχ hψ).L q)) |>.comp
          ((P.optics hχ hψ).proj q)),fun θ hθ => ⟨fun χ hχ => by
    have hR : (P.optics hχ hψ).Smooth (fun q => (P.optics hχ hψ).Rop q.1) :=
      .lift (P.optics hχ hψ).toLocalMetric.smooth_Rop
    have hg : (P.optics hχ hψ).Smooth
        (fun q => ((P.optics hχ hψ).g q.1).flip ((P.optics hχ hψ).B q)) :=
      (P.optics hχ hψ).toLocalMetric.smooth_metric.flip.apply LocalOptics.smooth_B
    exact Patch.Smooth.clm one (((Patch.Smooth.const (1/2:ℝ)).smul (hg.comp
      ((hR.flip.apply LocalOptics.smooth_B).flip.apply LocalOptics.smooth_L))).comp
        LocalOptics.smooth_proj),fun χ hχ p hp hx => by
    ext m
    have hj := P.jet_chart hχ hψ hp hx hθ
    have h₁ := P.L_chart hχ hψ hp hx hθ
    have h₂ : (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)) =
      frame χ p (P.proj p θ (m 0)) := (hj.proj (m 0)).symm
    have h₃ : (P.optics hχ hψ).B (coords χ p,ψ θ) = frame χ p (P.B p θ) := hj.B.symm
    have h₄ := four_optics (P := P) hψ hχ hp hx (P.proj p θ (m 0)) (P.B p θ) (P.B p θ) (P.L p θ)
    change betaBar P p θ (m 0) = (1/2) * (P.optics hχ hψ).four (coords χ p)
      ((P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)))
      ((P.optics hχ hψ).B (coords χ p,ψ θ)) ((P.optics hχ hψ).B (coords χ p,ψ θ))
      ((P.optics hχ hψ).L (coords χ p,ψ θ))
    rw [betaBar_apply,h₁,h₂,h₃,h₄]⟩⟩

/-! ### Constant fields on the model space -/

section Model

variable {D : NormalSlab J E E} {P : PositivePhase D G O}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,G) ∞ A] in
private theorem smooth_differential {χ : OpenPartialHomeomorph E E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ E) (v : E) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ χ (χ.symm y) v) χ.target := by
  have h₁ : ContDiffOn ℝ ∞ χ χ.source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)
  have h₂ : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact ((h₁.fderiv_of_isOpen χ.open_source (by simp)).comp h₂
    fun y hy => χ.map_target hy).clm_apply contDiffOn_const

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- A constant slice vector is a smooth field in every chart. -/
theorem joint_const (v : E) : P.JointVector (fun _ _ => ((0:ℝ),v)) := fun χ hχ ψ hψ => by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × E => ((0:ℝ),fderiv ℝ χ (χ.symm z.2) v))
      (P.optics hχ hψ).toPatch.K :=
    contDiffOn_const.prodMk ((smooth_differential hχ v).comp contDiffOn_snd fun z hz => hz.2.2)
  refine (Patch.Smooth.lift h).congr fun q _ => ?_
  change ((0:ℝ),(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ (χ.symm q.1.2) : E →L[ℝ] E) v) = _
  rw [mfderiv_eq_fderiv]
  rfl

end Model

end Curvature.Dispersive.Rays
