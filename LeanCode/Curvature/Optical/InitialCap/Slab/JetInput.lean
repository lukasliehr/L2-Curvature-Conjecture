import Curvature.Optical.InitialCap.Slab.SameInput
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# The optical jet of a phase and the fields of a boundary input

For Definitions `st:a19-angular-heat:setting` and `st:fm115-2:assembly-input`. The broad records use
the first order jet of an increasing phase on a normal slab, with spacetime forms extended by the
screen projection. The physical cap uses the boundary input of one direction with spatial forms.
If the slab, the metric and the phase have the same values, the two families of fields agree at
every point of the closed slab.
-/

open Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.BoundaryOptics

open AngularGeometry (NormalSlab PositivePhase)
open NormalFoliation

variable {c : ℝ} {J : Time.Domain} {D : NormalSlab J X X} {G A : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A] {O : Set A}

/-- An input with the lapse, the slice metrics and the values of a phase at one angle. -/
structure JetInput (P : PositivePhase D G O) (θ : A) (I : Input c) : Prop where
  times : J.carrier = Icc 0 c
  lapse : EqOn I.a.n D.n (slab c)
  metric : EqOn (spatial I.a) D.slice (slab c)
  phase : EqOn I.u (P.phase θ) (slab c)

namespace JetInput
variable {P : PositivePhase D G O} {θ : A} {I : Input c} (H : JetInput P θ I) {z : ℝ × X}
  (hz : z ∈ slab c)
include H hz

theorem b : P.b z θ = I.b z := by
  rw [Input.b,I.time_eq hz,H.lapse hz,PositivePhase.b,NormalSlab.rate,H.times,
    derivWithin_congr (fun t ht => H.phase (ClosedData.mem (p := (t,z.2)) ht)) (H.phase hz)]

theorem N : P.N z θ = ((0:ℝ),I.N z) := by
  have hd : DifferentiableWithinAt ℝ I.u (slab c) z :=
    ((I.u_ext z hz).regular hz).differentiableWithinAt (by simp)
  have hf : (fun x => P.phase θ (z.1,x)) = fun x => I.u (z.1,x) :=
    funext fun x => (H.phase (ClosedData.mem (p := (z.1,x)) hz.1)).symm
  have hg : P.gradU z θ = grad I.a I.u z := by
    rw [PositivePhase.gradU,PhaseSlab.grad_eq,hf,grad,H.metric hz,
      (ClosedData.slice_fderiv (z := z) hz.1 hd).fderiv]
    rfl
  rw [PositivePhase.N,H.b hz,hg,Input.N,neg_smul]

theorem L : P.L z θ = I.L z := by
  rw [PositivePhase.L,H.N hz,Input.L,I.T_slab D H.lapse hz]
  rfl

theorem B : P.B z θ = I.B z := by
  rw [PositivePhase.B,H.N hz,Input.B,I.T_slab D H.lapse hz]
  rfl

/-- The screen projection of a spacetime vector is the spatial projection of its second entry. -/
theorem proj (Y : ℝ × X) : (P.jet z θ).proj Y = ((0:ℝ),I.proj z Y.2) := by
  have hn : D.n z ≠ 0 := by
    rw [← H.lapse hz]
    exact (I.positive z hz).ne'
  have hs : D.slice z Y.2 (I.N z) = spatial I.a z (I.N z) Y.2 := by
    rw [← H.metric hz]
    exact I.spatial_symm hz _ _
  rw [AngularGeometry.Jet.proj_apply]
  change Y + D.metric z Y (D.T z) • D.T z - D.metric z Y (P.N z θ) • P.N z θ = _
  rw [H.N hz,PhaseSlab.metric_slice,PhaseSlab.metric_slice,Input.proj_apply,← hs]
  refine Prod.ext ?_ ?_
  · change Y.1 + (-(D.n z)^2 * Y.1 * (D.n z)⁻¹ + D.slice z Y.2 0) * (D.n z)⁻¹ -
      (-(D.n z)^2 * Y.1 * 0 + D.slice z Y.2 (I.N z)) * 0 = 0
    rw [map_zero]
    field_simp
    ring
  · change Y.2 + (-(D.n z)^2 * Y.1 * (D.n z)⁻¹ + D.slice z Y.2 0) • (0:X) -
      (-(D.n z)^2 * Y.1 * 0 + D.slice z Y.2 (I.N z)) • I.N z = Y.2 - D.slice z Y.2 (I.N z) • I.N z
    rw [smul_zero,add_zero,mul_zero,zero_add]

theorem k (v w : X) : (P.jet z θ).k ((0:ℝ),v) ((0:ℝ),w) = I.k z v w := by
  rw [PositivePhase.jet_k,I.k_slab D H.times H.lapse H.metric hz]

theorem chi (Y Z : ℝ × X) : (P.jet z θ).chi Y Z = I.chi z Y.2 Z.2 := by
  have hL : EqOn I.L (fun q => P.L q θ) (slab c) := fun y hy => (H.L hy).symm
  obtain ⟨h₁,h₂⟩ := I.cov_slab D H.times H.lapse H.metric hL hz
  rw [AngularGeometry.Jet.chi_apply,H.proj hz,H.proj hz]
  change D.metric z (D.cov z (fun q => P.L q θ) ((0:ℝ),I.proj z Y.2)) ((0:ℝ),I.proj z Z.2) = _
  rw [← h₁,← h₂]
  rfl

theorem kappa (Y : ℝ × X) : (P.jet z θ).kappa Y = I.k z (I.N z) (I.proj z Y.2) := by
  rw [AngularGeometry.Jet.kappa_apply,H.proj hz,← H.k hz]
  change (P.jet z θ).k (P.N z θ) _ = _
  rw [H.N hz]

theorem zeta (Y : ℝ × X) : (P.jet z θ).zeta Y =
    I.k z (I.N z) (I.proj z Y.2) + dx c (Real.log ∘ I.b) z (I.proj z Y.2) := by
  have hs : Slab.side J.carrier X = slab c := by
    rw [Slab.side,H.times]
    rfl
  have hb : EqOn (P.logb θ) (Real.log ∘ I.b) (slab c) := fun y hy => congrArg Real.log (H.b hy)
  rw [AngularGeometry.Jet.zeta_apply,H.kappa hz,H.proj hz]
  refine congrArg (_ + ·) ?_
  change fderivWithin ℝ (P.logb θ) (Slab.side J.carrier X) z ((0:ℝ),I.proj z Y.2) = _
  rw [hs,fderivWithin_congr hb (hb hz)]
  rfl

end JetInput
end Curvature.Optical.BoundaryOptics
