import Curvature.Optical.Buffer.Angular.AngularSmooth
import Curvature.Optical.Buffer.Angular.ShearDerivatives
import Curvature.Optical.Buffer.Angular.SpatialSize
import Curvature.Optical.Buffer.UpperTriangle

/-!
# Slab arrays of the normal and the null second form

For steps 2 and 3 of `st:a19-angular-symbol:global`. The entries `g(J_ωe_k,E_i)`, `χ_ω(E_i,E_j)`
and `τ_ω` are smooth in the point and the angle at each fixed time, so they form arrays to which
the comparison of `st:a19-optical-buffer:freezing` applies. The derivative of the array of `J` in
the angle is computed from the radial extension, and the operator norms of the angular
differentials are at most the square sums over a round orthonormal basis.
-/

open Filter IsManifold Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD angularD_comp)
open Initial.CapArea (project)
open PhaseSlab (planeBasis)

namespace PhaseSlab

section Joint

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : NormalSlab J E M}

/-- The values of a jointly smooth tensor on smooth fields which do not depend on the angle. -/
theorem joint_evaluation {O : Set A} {P : PositivePhase D G O} {r : ℕ}
    {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.JointTensor T) {Y : Fin r → ℝ × M → ℝ × E}
    (hY : ∀ i, SmoothVector J (Y i)) : P.JointFunction fun p θ => T p θ fun i => Y i p :=
  .of fun ψ hψ => ⟨fun χ _ q => PositivePhase.tensorIn χ ψ T q fun i => rep χ (Y i) q.1,
    fun θ hθ =>
    { smooth := fun χ hχ => Patch.Smooth.eval (hT χ hχ ψ hψ) fun i => Patch.Smooth.lift (hY i χ hχ)
      value := fun χ hχ p hp hx => by
        rw [(hT.comp hψ hθ).value χ hχ p hp hx]
        simp only [rep_coords hx]
        rfl }⟩

/-- The pairing of the normal with a smooth field which does not depend on the angle. -/
theorem joint_normal_pair [IsManifold 𝓘(ℝ,G) ∞ A] {O : Set A} {P : PositivePhase D G O}
    {X : ℝ × M → ℝ × E} (hX : SmoothVector J X) :
    P.JointFunction fun p θ => D.metric p (P.N p θ) (X p) :=
  .of fun ψ hψ => ⟨fun χ hχ q => (P.optics hχ hψ).g q.1 ((P.optics hχ hψ).N q) (rep χ X q.1),
    fun θ hθ =>
    { smooth := fun χ hχ => ((Patch.Smooth.lift (P.optics hχ hψ).smooth_g).clm_apply
        LocalOptics.smooth_N).clm_apply (Patch.Smooth.lift (hX χ hχ))
      value := fun χ hχ p hp hx => by
        rw [P.N_chart hχ hψ hp hx hθ,rep_coords hx]
        exact (P.jet_chart hχ hψ hp hx hθ).g _ _ }⟩

/-- A jointly smooth function at a fixed time is smooth on the product of the slice and the
angles. -/
theorem joint_time [IsManifold 𝓘(ℝ,G) ∞ A] {P : PositivePhase D G (univ : Set A)}
    {f : ℝ × M → A → F} (hf : P.JointFunction f) {t : ℝ} (ht : t ∈ J.carrier) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,G)) 𝓘(ℝ,F) ∞ fun z : M × A => f (t,z.1) z.2 := by
  rintro ⟨x,θ⟩
  let χ := chartAt E x
  let ψ := chartAt G θ
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas _
  have hx : x ∈ χ.source := mem_chart_source E x
  have ha : θ ∈ ψ.source := mem_chart_source G θ
  have h1 : ContDiffOn ℝ ∞ (fun q : E × G => PositivePhase.functionIn χ ψ f ((t,q.1),q.2))
      (χ.target ×ˢ ψ.target) :=
    ContDiffOn.comp (g := PositivePhase.functionIn χ ψ f) (hf χ hχ ψ hψ)
      (f := fun q : E × G => ((t,q.1),q.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_patchK.mpr ⟨ht,hq.1⟩,hq.2,mem_univ _⟩
  have h2 : ContDiffAt ℝ ∞ (fun q : E × G => PositivePhase.functionIn χ ψ f ((t,q.1),q.2))
      (χ x,ψ θ) := h1.contDiffAt ((χ.open_target.prod ψ.open_target).mem_nhds
        ⟨χ.map_source hx,ψ.map_source ha⟩)
  have h3 : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,G)) 𝓘(ℝ,E × G) ∞ (fun z : M × A => (χ z.1,ψ z.2))
      (x,θ) := by
    have h4 : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,G)) 𝓘(ℝ,E) ∞ (fun z : M × A => χ z.1) (x,θ) :=
      (contMDiffAt_of_mem_maximalAtlas hχ hx).comp (x,θ) contMDiffAt_fst
    have h5 : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,G)) 𝓘(ℝ,G) ∞ (fun z : M × A => ψ z.2) (x,θ) :=
      (contMDiffAt_of_mem_maximalAtlas hψ ha).comp (x,θ) contMDiffAt_snd
    exact h4.prodMk_space h5
  refine (ContMDiffAt.comp (g := fun q : E × G =>
    PositivePhase.functionIn χ ψ f ((t,q.1),q.2)) (x,θ) h2.contMDiffAt h3).congr_of_eventuallyEq ?_
  filter_upwards [(χ.open_source.prod ψ.open_source).mem_nhds ⟨hx,ha⟩] with z hz
  change f (t,z.1) z.2 = f (t,χ.symm (χ z.1)) (ψ.symm (ψ z.2))
  rw [χ.left_inv hz.1,ψ.left_inv hz.2]

end Joint

/-- The derivative of a smooth map in the projection of a fixed direction is smooth in the point and
the angle. -/
theorem project_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Space × Sphere → V}
    (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ f) (w : Space) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ fun z : Space × Sphere =>
      angularD (fun ν => f (z.1,ν)) z.2 (project z.2 w) := by
  let G : Space × Space → V := fun q =>
    fderiv ℝ (Initial.Cap.Outer.lift f) q (0,w - ⟪q.2,w⟫ • q.2)
  have h1 (z : Space × Sphere) : angularD (fun ν => f (z.1,ν)) z.2 (project z.2 w) =
      G (z.1,z.2.val) := Buffer.angularD_lift (hf.of_le (by simp)) z.1 z.2 _
  rintro ⟨x,θ⟩
  have h2 : ContDiffAt ℝ ∞ G (x,θ.val) := by
    have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (Initial.Cap.Outer.lift f)) (x,θ.val) :=
      (Buffer.lift_smoothAt (n := ∞) le_rfl hf (q := (x,θ.val))
        (ne_zero_of_mem_unit_sphere θ)).fderiv_right (by simp)
    refine h3.clm_apply (contDiffAt_const.prodMk (contDiffAt_const.sub ?_))
    exact (contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd
  have h4 : ContMDiffAt (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space × Space) ∞
      (fun q : Space × Sphere => (q.1,q.2.val)) (x,θ) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp (x,θ) contMDiffAt_snd)
  exact (ContMDiffAt.comp (g := G) (x,θ) h2.contMDiffAt h4).congr_of_eventuallyEq
    (.of_forall h1)

end PhaseSlab

namespace Buffer

/-! ### Arrays from their entries -/

section Entries

variable {S : ℝ} {ι : Type*} [Fintype ι] {f : ι → ℝ × Space → Sphere → ℝ}

/-- An array whose entries are continuous on the slab and continuously differentiable at each fixed
time. -/
theorem SlabArray.of_entries
    (hc : ∀ i θ, ContinuousOn (fun p => f i p θ) (Icc 0 S ×ˢ (univ : Set Space)))
    (hs : ∀ i, ∀ t ∈ Icc 0 S, ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) 1
      fun z : Space × Sphere => f i (t,z.1) z.2) :
    SlabArray S fun p θ => WithLp.toLp 2 fun i => f i p θ where
  borel θ := by
    have h : ContinuousOn (fun p => (WithLp.toLp 2 fun i => f i p θ : EuclideanSpace ℝ ι))
        (Icc 0 S ×ˢ (univ : Set Space)) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => hc i θ)
    exact (continuousOn_iff_continuous_restrict.mp h).measurable
  smooth t ht := by
    let e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
    exact e.contMDiff.comp (contMDiff_pi_space.mpr fun i => hs i t ht)

/-- The operator norm of the angular differential of an array is at most the square sum of the
derivatives of its entries over a round orthonormal basis. -/
theorem angleSize_le {p : ℝ × Space} {θ : Sphere}
    (hd : ∀ i, ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) 1 (f i p) θ) :
    angleSize (fun p θ => (WithLp.toLp 2 fun i => f i p θ : EuclideanSpace ℝ ι)) θ p ≤
      √(∑ a, ∑ i, angularD (f i p) θ (planeBasis θ a) ^ 2) := by
  let e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
  have hF : MDifferentiableAt (𝓡 2) 𝓘(ℝ,EuclideanSpace ℝ ι)
      (fun θ => (WithLp.toLp 2 fun i => f i p θ : EuclideanSpace ℝ ι)) θ :=
    (e.contMDiff.contMDiffAt.comp θ (contMDiffAt_pi_space.mpr hd)).mdifferentiableAt one_ne_zero
  refine (opNorm_le_columns (planeBasis θ) _).trans_eq (congrArg Real.sqrt ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  let P : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have h := angularD_comp (A := P) P.differentiableAt hF (planeBasis θ a)
  rw [P.fderiv] at h
  exact h.symm

end Entries

end Buffer
end Curvature.Optical
