import Curvature.Optical.Buffer.Angular.SameSlab
import Curvature.Optical.PhaseSlab.ScreenFields

/-!
# Lengths of the ordinary fields of a phase

For `st:fd115-1:ordinary`. The fields `χ,k_P,ζ,κ,κ̄,d,ν,d_Pb,∇N,τ`, the derivatives of `b`, `τ` and
`c = b⁻¹τ`, the slice tensors `k`, `𝔞` and the first derivatives of `χ`, `ζ`, `χ̂` as lengths at the
points of the slab. Screen slots have the induced metric, slice slots the slice metric and spacetime
slots the observer metric. The lengths depend on the values on the closed slab only.
-/

open Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open FixedFace (turnObserver)
open Angular (Space)
open PhaseSlab (amplitude chiHat covE)

/-- The names of the ordinary fields and of their first derivatives. -/
inductive OrdinaryLength
  | chi | kP | zeta | kappa | kappaBar | d | nu | dPb | gradN | tau
  | Bb | Btau | dPtau | gradb | gradtau | k | acc
  | nablaChi | nablaZeta | Lchi | Lzeta | BchiHat | Bchi | dc | c
  | dPc | Lc | Bc | Lb | Ltau

variable {J : Time.Domain} {M G A : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {D D' : NormalSlab J Space M} {O : Set A}

/-- The projection of spacetime vectors to the slice. -/
def spatial : Lin (ℝ × Space) (ℝ × Space) :=
  (ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The slice derivative `∇N`, extended by the projection to the slice. -/
def gradN (P : PositivePhase D G O) (θ : A) (q : ℝ × M) : Lin (ℝ × Space) (ℝ × Space) :=
  ((ContinuousLinearMap.inr ℝ ℝ Space).comp (covE D q fun q => PhaseSlab.normal P q θ)).comp
    spatial

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The second form of the slice, extended by the projection to the slice. -/
def secondForm (D : NormalSlab J Space M) (q : ℝ × M) : Form (ℝ × Space) :=
  (D.k q).bilinearComp (.snd ℝ ℝ Space) (.snd ℝ ℝ Space)

/-- The lengths of the ordinary fields at the angle θ. -/
def ordinaryLength (P : PositivePhase D G O) (θ : A) : OrdinaryLength → ℝ × M → ℝ
  | .chi, q => P.size q θ (two (P.jet q θ).chi)
  | .kP, q => P.size q θ (two (P.jet q θ).eta)
  | .zeta, q => P.size q θ (one (P.jet q θ).zeta)
  | .kappa, q => P.size q θ (one (P.jet q θ).kappa)
  | .kappaBar, q => P.size q θ (one (P.jet q θ).U)
  | .d, q => |(P.jet q θ).d|
  | .nu, q => |(P.jet q θ).nu|
  | .dPb, q => P.size q θ (one (P.gradP θ (fun q => P.b q θ) q))
  | .gradN, q => turnObserver D q (gradN P θ q)
  | .tau, q => |PhaseSlab.tau P q θ|
  | .Bb, q => |diff J (fun q => P.b q θ) q (P.B q θ)|
  | .Btau, q => |diff J (fun q => PhaseSlab.tau P q θ) q (P.B q θ)|
  | .dPtau, q => P.size q θ (one (P.gradP θ (fun q => PhaseSlab.tau P q θ) q))
  | .gradb, q => D.length q (D.grad q fun q => P.b q θ)
  | .gradtau, q => D.length q (D.grad q fun q => PhaseSlab.tau P q θ)
  | .k, q => PhaseSlab.size D q (two (secondForm D q))
  | .acc, q => D.length q (D.grad q P.logn)
  | .nablaChi, q => P.size q θ (P.nabla θ (fun q => two (P.jet q θ).chi) q)
  | .nablaZeta, q => P.size q θ (P.nabla θ (fun q => one (P.jet q θ).zeta) q)
  | .Lchi, q => P.size q θ (P.DP θ (fun q => two (P.jet q θ).chi) q (P.L q θ))
  | .Lzeta, q => P.size q θ (P.DP θ (fun q => one (P.jet q θ).zeta) q (P.L q θ))
  | .BchiHat, q => P.size q θ (P.DP θ (fun q => two (chiHat P q θ)) q (P.B q θ))
  | .Bchi, q => P.size q θ (P.DP θ (fun q => two (P.jet q θ).chi) q (P.B q θ))
  | .dc, q => PhaseSlab.size D q (one (diff J (fun q => amplitude P q θ) q))
  | .c, q => |amplitude P q θ|
  | .dPc, q => P.size q θ (one (P.gradP θ (fun q => amplitude P q θ) q))
  | .Lc, q => |diff J (fun q => amplitude P q θ) q (P.L q θ)|
  | .Bc, q => |diff J (fun q => amplitude P q θ) q (P.B q θ)|
  | .Lb, q => |diff J (fun q => P.b q θ) q (P.L q θ)|
  | .Ltau, q => |diff J (fun q => PhaseSlab.tau P q θ) q (P.L q θ)|

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem ordinaryLength_nonneg (P : PositivePhase D G O) (θ : A) (m : OrdinaryLength)
    (q : ℝ × M) : 0 ≤ ordinaryLength P θ m q := by
  cases m
  case d | nu | tau | Bb | Btau | c | Lc | Bc | Lb | Ltau => exact abs_nonneg _
  case gradN => exact FixedFace.turnObserver_nonneg _
  case k | dc => exact PhaseSlab.size_nonneg D _
  case gradb | gradtau | acc => exact Real.sqrt_nonneg _
  all_goals exact P.size_nonneg _

namespace SamePhase

variable {P : PositivePhase D G O} {P' : PositivePhase D' G O} (h : SamePhase P P') {q : ℝ × M}
    (hq : q.1 ∈ J.carrier) (θ : A)
include h hq

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem tau : PhaseSlab.tau P q θ = PhaseSlab.tau P' q θ := by
  rw [PhaseSlab.tau,PhaseSlab.tau,h.slab.metric hq,h.jet hq]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem chiHat : PhaseSlab.chiHat P q θ = PhaseSlab.chiHat P' q θ := by
  rw [PhaseSlab.chiHat,PhaseSlab.chiHat,h.tau hq,h.jet hq]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem amplitude : PhaseSlab.amplitude P q θ = PhaseSlab.amplitude P' q θ := by
  rw [PhaseSlab.amplitude,PhaseSlab.amplitude,h.tau hq,h.b hq]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem gradN : gradN P θ q = gradN P' θ q := by
  have hn : SameValues J (fun q => PhaseSlab.normal P q θ) fun q => PhaseSlab.normal P' q θ :=
    fun q hq => congrArg Prod.snd (h.N hq θ)
  rw [Buffer.gradN,Buffer.gradN,h.slab.covE hq hn]

/-- The ordinary lengths agree for phases with the same values on the closed slab. -/
theorem ordinaryLength (m : OrdinaryLength) :
    ordinaryLength P θ m q = ordinaryLength P' θ m q := by
  have hb : SameValues J (fun q => P.b q θ) fun q => P'.b q θ := fun q hq => h.b hq θ
  have ht : SameValues J (fun q => PhaseSlab.tau P q θ) fun q => PhaseSlab.tau P' q θ :=
    fun q hq => h.tau hq θ
  have hc : SameValues J (fun q => PhaseSlab.amplitude P q θ) fun q => PhaseSlab.amplitude P' q θ :=
    fun q hq => h.amplitude hq θ
  have hn : SameValues J P.logn P'.logn := fun q hq => congrArg Real.log (h.slab.lapse q hq)
  have hχ : SameValues J (fun q => two (P.jet q θ).chi) fun q => two (P'.jet q θ).chi :=
    fun q hq => by dsimp only; rw [h.jet hq]
  have hζ : SameValues J (fun q => one (P.jet q θ).zeta) fun q => one (P'.jet q θ).zeta :=
    fun q hq => by dsimp only; rw [h.jet hq]
  have hh : SameValues J (fun q => two (PhaseSlab.chiHat P q θ)) fun q =>
      two (PhaseSlab.chiHat P' q θ) := fun q hq => by
    dsimp only; rw [h.chiHat hq]
  cases m <;> simp only [Buffer.ordinaryLength]
  case chi | kP | zeta | kappa | kappaBar => rw [h.size hq,h.jet hq]
  case d | nu => rw [h.jet hq]
  case dPb => rw [h.size hq,h.gradP hq θ hb]
  case dPtau => rw [h.size hq,h.gradP hq θ ht]
  case dPc => rw [h.size hq,h.gradP hq θ hc]
  case gradN =>
    rw [h.gradN hq,FixedFace.turnObserver,FixedFace.turnObserver,h.slab.size hq,
      h.slab.observer hq]
  case tau => rw [h.tau hq]
  case c => rw [h.amplitude hq]
  case Bb => rw [diff_same hb hq,h.B hq]
  case Btau => rw [diff_same ht hq,h.B hq]
  case Bc => rw [diff_same hc hq,h.B hq]
  case Lb => rw [diff_same hb hq,h.L hq]
  case Ltau => rw [diff_same ht hq,h.L hq]
  case Lc => rw [diff_same hc hq,h.L hq]
  case gradb => rw [h.slab.grad hq hb,h.slab.length hq]
  case gradtau => rw [h.slab.grad hq ht,h.slab.length hq]
  case acc => rw [h.slab.grad hq hn,h.slab.length hq]
  case k => rw [h.slab.size hq,secondForm,secondForm,h.slab.k hq]
  case dc => rw [h.slab.size hq,diff_same hc hq]
  case nablaChi => rw [h.size hq,h.nabla hq θ hχ]
  case nablaZeta => rw [h.size hq,h.nabla hq θ hζ]
  case Lchi => rw [h.size hq,h.DP hq θ hχ,h.L hq]
  case Lzeta => rw [h.size hq,h.DP hq θ hζ,h.L hq]
  case BchiHat => rw [h.size hq,h.DP hq θ hh,h.B hq]
  case Bchi => rw [h.size hq,h.DP hq θ hχ,h.B hq]

end SamePhase

end Curvature.Optical.Buffer
