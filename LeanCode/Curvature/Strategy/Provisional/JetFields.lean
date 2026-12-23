import Curvature.Dispersive.Rays.Operators
import Curvature.Optical.InitialCap.Slab.JetInput

/-!
# The remaining fields of a phase as fields of a boundary input

For Lemma `st:fd152-2:cap-traces`. If a boundary input has the lapse, the slice metrics and the
values of an increasing phase at one angle, then also the trace, the two defects, `κ̄`, `d_P log b`,
`μ = Bτ - ντ` and `Bb` agree at every point of the closed slab. The trace of the spacetime form is
the sum over a screen frame, which is also an orthonormal frame of the section.
-/

open Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.Provisional

open Dispersive.Rays (mu Bb)
open Optical
open Optical.AngularGeometry (Jet NormalSlab PositivePhase)
open Optical.BoundaryOptics (Input JetInput X slab spatial dx diff)
open NormalFoliation

variable {c : ℝ} {J : Time.Domain} {D : NormalSlab J X X} {G A : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A] {O : Set A}
    {P : PositivePhase D G O} {θ : A} {I : Input c} (H : JetInput P θ I) {z : ℝ × X}
    (hz : z ∈ slab c)

/-- The spacetime differential on the slab in the Cartesian chart. -/
theorem jet_diff {f g : ℝ × X → ℝ} (hJ : J.carrier = Icc 0 c) (h : EqOn f g (slab c))
    (hz : z ∈ slab c) : NormalSlab.diff J f z = diff c g z := by
  have hs : Slab.side J.carrier X = slab c := by
    rw [Slab.side,hJ]
    rfl
  change fderivWithin ℝ f (Slab.side J.carrier X) z = _
  rw [hs,fderivWithin_congr h (h hz)]
  rfl

include H hz

theorem jet_lapse (Y : ℝ × X) : (P.jet z θ).dn ((P.jet z θ).proj Y) =
    dx c (Real.log ∘ I.a.n) z (I.proj z Y.2) := by
  have hn : EqOn P.logn (Real.log ∘ I.a.n) (slab c) := fun y hy =>
    congrArg Real.log (H.lapse hy).symm
  rw [H.proj hz]
  exact DFunLike.congr_fun (jet_diff H.times hn hz) ((0:ℝ),I.proj z Y.2)

theorem jet_logb (Y : ℝ × X) : (P.jet z θ).db ((P.jet z θ).proj Y) =
    dx c (Real.log ∘ I.b) z (I.proj z Y.2) := by
  have hb : EqOn (P.logb θ) (Real.log ∘ I.b) (slab c) := fun y hy => congrArg Real.log (H.b hy)
  rw [H.proj hz]
  exact DFunLike.congr_fun (jet_diff H.times hb hz) ((0:ℝ),I.proj z Y.2)

theorem jet_eta (Y Z : ℝ × X) :
    (P.jet z θ).eta Y Z = I.k z (I.proj z Y.2) (I.proj z Z.2) := by
  change (P.jet z θ).k ((P.jet z θ).proj Y) ((P.jet z θ).proj Z) = _
  rw [H.proj hz,H.proj hz,H.k hz]

theorem jet_kappaBar (Y : ℝ × X) : (P.jet z θ).U Y =
    I.k z (I.N z) (I.proj z Y.2) - dx c (Real.log ∘ I.a.n) z (I.proj z Y.2) :=
  congrArg₂ (· - ·) (H.kappa hz Y) (jet_lapse H hz Y)

/-- The two defects `d = δ - q` and `ν = δ + q`. -/
theorem jet_defects : (P.jet z θ).d = I.defect z ∧ (P.jet z θ).nu = I.nu z := by
  have hN : (P.jet z θ).N = ((0:ℝ),I.N z) := H.N hz
  have hn : EqOn P.logn (Real.log ∘ I.a.n) (slab c) := fun y hy =>
    congrArg Real.log (H.lapse hy).symm
  have h₁ : (P.jet z θ).delta = I.delta z := by
    rw [Jet.delta,hN,H.k hz]
    rfl
  have h₂ : (P.jet z θ).qn = I.q z := by
    rw [Jet.qn,hN]
    exact DFunLike.congr_fun (jet_diff H.times hn hz) ((0:ℝ),I.N z)
  exact ⟨congrArg₂ (· - ·) h₁ h₂,congrArg₂ (· + ·) h₁ h₂⟩

/-- The derivative of the null lapse along `B`. -/
theorem jet_incoming : Bb P z θ = diff c I.b z (I.B z) := by
  rw [Bb,H.B hz]
  exact DFunLike.congr_fun (jet_diff H.times (fun y hy => H.b hy) hz) (I.B z)

section Angle
variable (hθ : θ ∈ O)
include hθ

theorem jet_regular : I.regular z := fun h => by
  have ht : z.1 ∈ J.carrier := H.times ▸ hz.1
  have hp : 0 < P.b z θ := inv_pos.mpr (P.positive z ht θ hθ)
  rw [H.b hz,Input.b,I.length hz,BoundaryOptics.grad,h,map_zero,map_zero,Real.sqrt_zero,
    inv_zero] at hp
  exact lt_irrefl _ hp

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The spacetime trace of `χ` is the trace on the section. -/
theorem jet_trace : PhaseSlab.tau P z θ = I.tau z := by
  have ht : z.1 ∈ J.carrier := H.times ▸ hz.1
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame P ht hθ
  have hp (v : X) : I.proj z v = ∑ B, spatial I.a z (e B).2 v • (e B).2 := by
    have h := congrArg Prod.snd ((H.proj hz ((0:ℝ),v)).symm.trans (he.proj ht hθ ((0:ℝ),v)))
    rw [Prod.snd_sum] at h
    refine h.trans (Finset.sum_congr rfl fun B _ => ?_)
    have hm : D.metric z ((0:ℝ),v) (e B) = spatial I.a z (e B).2 v := by
      rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add,← H.metric hz]
      exact I.spatial_symm hz _ _
    exact congrArg (· • (e B).2) hm
  rw [he.tau ht hθ,(I.contractions hz (jet_regular H hz hθ) (fun B => (e B).2) hp).1]
  exact Finset.sum_congr rfl fun B _ => H.chi hz _ _

/-- The mass aspect `μ = Bτ - ντ`. -/
theorem jet_mass : mu P z θ = I.mass z := by
  have h : EqOn (fun q => PhaseSlab.tau P q θ) I.tau (slab c) := fun y hy => jet_trace H hy hθ
  rw [mu,H.B hz,(jet_defects H hz).2,jet_trace H hz hθ,jet_diff H.times h hz]
  rfl

end Angle
end Curvature.Strategy.Provisional
