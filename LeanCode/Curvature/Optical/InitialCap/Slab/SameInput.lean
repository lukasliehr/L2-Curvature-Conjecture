import Curvature.Optical.BoundaryOptics.Mass
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# Boundary inputs with the same values on the closed slab

For Definition `st:fm115-2:assembly-input`. The optical fields of an increasing phase on
`[0,c] × ℝ³` are built from one-sided derivatives on the closed slab. Hence two inputs with the same
lapse, slice metrics and phase there have the same null lapse, normal, null vectors, screen
projection, forms, traces and mass aspect at every point, the caps included. The second form is
also the one of any normal slab with the same lapse and metric.
-/

open Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.BoundaryOptics

open AngularGeometry (NormalSlab)
open NormalFoliation
open ClosedData (productForm)

variable {c : ℝ}

/-- The spacetime connection of an input is the one of a normal slab with the same lapse and
metric. -/
theorem Input.cov_slab (I : Input c) {J : Time.Domain} (D : NormalSlab J X X)
    (hJ : J.carrier = Icc 0 c) (hn : EqOn I.a.n D.n (slab c))
    (hh : EqOn (spatial I.a) D.slice (slab c)) {Y Y' : ℝ × X → ℝ × X}
    (hY : EqOn Y Y' (slab c)) {z : ℝ × X} (hz : z ∈ slab c) :
    I.G z = D.metric z ∧ I.cov Y z = D.cov z Y' := by
  have hG : EqOn I.G D.metric (slab c) := fun y hy => congrArg₂ productForm (hn hy) (hh hy)
  have hs : Slab.side J.carrier X = slab c := by
    rw [Slab.side,hJ]
    rfl
  refine ⟨hG hz,ContinuousLinearMap.ext fun u => ?_⟩
  rw [NormalSlab.cov_space,hs,← fderivWithin_congr hG (hG hz),← fderivWithin_congr hY (hY hz),
    ← hG hz,← hY hz]
  rfl

theorem Input.T_slab (I : Input c) {J : Time.Domain} (D : NormalSlab J X X)
    (hn : EqOn I.a.n D.n (slab c)) : EqOn I.T D.T (slab c) := fun y hy => by
  change (I.a.n y)⁻¹ • ((1,0) : ℝ × X) = ((D.n y)⁻¹,0)
  rw [hn hy]
  simp

/-- The second form of an input is the one of a normal slab with the same lapse and metric. -/
theorem Input.k_slab (I : Input c) {J : Time.Domain} (D : NormalSlab J X X)
    (hJ : J.carrier = Icc 0 c) (hn : EqOn I.a.n D.n (slab c))
    (hh : EqOn (spatial I.a) D.slice (slab c)) : EqOn I.k D.k (slab c) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := I.cov_slab D hJ hn hh (I.T_slab D hn) hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [NormalSlab.k_apply,← h₁,← h₂]
  rfl

/-- The same lapse, slice metrics and phase on the closed slab. -/
structure SameInput (I I' : Input c) : Prop where
  lapse : EqOn I.a.n I'.a.n (slab c)
  metric : EqOn (spatial I.a) (spatial I'.a) (slab c)
  phase : EqOn I.u I'.u (slab c)

namespace SameInput
variable {I I' : Input c} (H : SameInput I I')
include H

theorem dx_eq : EqOn (dx c I.u) (dx c I'.u) (slab c) := fun z hz => by
  rw [dx,dx,diff,diff,fderivWithin_congr H.phase (H.phase hz)]

theorem grad_eq : EqOn (grad I.a I.u) (grad I'.a I'.u) (slab c) := fun z hz => by
  rw [grad,grad,H.metric hz,H.dx_eq hz]

theorem b : EqOn I.b I'.b (slab c) := fun z hz => by
  rw [Input.b,Input.b,Input.Tu,Input.Tu,H.lapse hz,diff,diff,
    fderivWithin_congr H.phase (H.phase hz)]

theorem N : EqOn I.N I'.N (slab c) := fun z hz => by
  rw [Input.N,Input.N,H.b hz,H.grad_eq hz]

theorem T : EqOn I.T I'.T (slab c) := fun z hz => by
  rw [Input.T,Input.T,NormalFoliation.normal,NormalFoliation.normal,H.lapse hz]

theorem L : EqOn I.L I'.L (slab c) := fun z hz => by
  rw [Input.L,Input.L,H.T hz,H.N hz]

theorem B : EqOn I.B I'.B (slab c) := fun z hz => by
  rw [Input.B,Input.B,H.T hz,H.N hz]

theorem G : EqOn I.G I'.G (slab c) := fun _ hz => congrArg₂ productForm (H.lapse hz) (H.metric hz)

theorem cov {Y Y' : ℝ × X → ℝ × X} (h : EqOn Y Y' (slab c)) :
    EqOn (I.cov Y) (I'.cov Y') (slab c) := fun z hz => by
  rw [Input.cov,Input.cov,Input.Γ,Input.Γ,fderivWithin_congr H.G (H.G hz),H.G hz,
    fderivWithin_congr h (h hz),h hz]

theorem second {Y Y' : ℝ × X → ℝ × X} (h : EqOn Y Y' (slab c)) :
    EqOn (I.second Y) (I'.second Y') (slab c) := fun _ hz => by
  rw [Input.second,Input.second,H.cov h hz,H.G hz]

theorem k : EqOn I.k I'.k (slab c) := fun _ hz => congrArg Neg.neg (H.second H.T hz)

theorem proj : EqOn I.proj I'.proj (slab c) := fun z hz => by
  rw [Input.proj,Input.proj,H.metric hz,H.N hz]

theorem chi : EqOn I.chi I'.chi (slab c) := fun z hz => by
  rw [Input.chi,Input.chi,H.second H.L hz,H.proj hz]

theorem tau : EqOn I.tau I'.tau (slab c) := fun z hz => by
  rw [Input.tau,Input.tau,Input.raised,Input.raised,H.metric hz,H.chi hz]

theorem lapses : EqOn I.defect I'.defect (slab c) ∧ EqOn I.nu I'.nu (slab c) := by
  have h₁ : EqOn I.delta I'.delta (slab c) := fun z hz => by
    rw [Input.delta,Input.delta,H.k hz,H.N hz]
  have h₂ : EqOn I.q I'.q (slab c) := fun z hz => by
    have h : EqOn (Real.log ∘ I.a.n) (Real.log ∘ I'.a.n) (slab c) := fun y hy =>
      congrArg Real.log (H.lapse hy)
    rw [Input.q,Input.q,diff,diff,fderivWithin_congr h (h hz),H.N hz]
  exact ⟨fun z hz => congrArg₂ (· - ·) (h₁ hz) (h₂ hz),
    fun z hz => congrArg₂ (· + ·) (h₁ hz) (h₂ hz)⟩

/-- The scalar `Bτ-ντ`. -/
theorem mass : EqOn I.mass I'.mass (slab c) := fun z hz => by
  rw [Input.mass,Input.mass,diff,diff,fderivWithin_congr H.tau (H.tau hz),H.B hz,H.lapses.2 hz,
    H.tau hz]

end SameInput
end Curvature.Optical.BoundaryOptics
