import Curvature.Registration.SmallGraph.Height
import Curvature.Registration.CapStart

/-!
# From a registered terminal cap to a starting branch

For `st:fe001-1:graphs` shrink the registered neighbourhood by the
strict inequalities before taking the common inverse. Its guaranteed
time width is uniform over the closed ball, so it contains one full
branch with the prescribed terminal section.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric

structure Cap (f : Registered d) (pstar : X → M) : Prop where
  continuous : ContinuousOn pstar (closedBall 0 4)
  labels : ∀ x ∈ closedBall (0:X) 4, coordinates t f.Y (pstar x) = (T,x)
  position : ∀ x ∈ closedBall (0:X) 4, f.Y (pstar x) 0 = 0
  normal : ∀ x ∈ closedBall (0:X) 4, pushedNormal I g t f.Y (pstar x) = axis 0
  registration : ∃ U, R1 I g t f.Y R.G R.ν d.U₁ U ∧ MapsTo pstar (closedBall 0 4) U

variable (ctrl : Control f a ε A B pstar) (cap : Cap f pstar)

include cap in
theorem Cap.start (ha : 0 < a) :
    ∃ b ψ η, Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar b T ψ η := by
  obtain ⟨U,hu,hp⟩ := cap.registration
  let W := U ∩ strict f a
  let K := pstar '' closedBall (0:X) 4
  have hw : R1 I g t f.Y R.G R.ν d.U₁ W :=
    ⟨hu.openSet.inter (strict_open f a),fun _ hq => hu.atPoint _ hq.1⟩
  have hm : K ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hp hx,?_,?_⟩
    · rw [cap.normal x hx,sub_self,norm_zero]; norm_num
    · rw [cap.position x hx,abs_zero]; positivity
  have hi : InjOn (coordinates t f.Y) K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [cap.labels _ hx,cap.labels _ hy] at he
    exact congrArg pstar (congrArg Prod.snd he)
  have he : coordinates t f.Y '' K = {T} ×ˢ closedBall (0:X) 4 := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [cap.labels _ hx]
      exact ⟨rfl,hx⟩
    · obtain ⟨s,x⟩ := z
      rintro ⟨hs,hx⟩
      change s = T at hs
      subst s
      exact ⟨_,⟨_,hx,rfl⟩,cap.labels _ hx⟩
  have hn : K.Nonempty := (nonempty_closedBall.mpr (by norm_num : (0:ℝ) ≤ 4)).image _
  obtain ⟨p,C,_,hC,hK,hW,δ,hδ,ht⟩ := h.cap_start_inverse d.smooth f.solution.smooth
    f.solution.extensions d.axis hw ((isCompact_closedBall _ _).image_of_continuousOn
      cap.continuous) hn hm hi he
  let b := max 0 (T-δ)
  have hb : b ∈ Ico 0 T := ⟨le_max_left _ _,max_lt h.lt (by linarith)⟩
  let D := graphDomain b T (radius 4 5 T)
  have hd : D ⊆ C.e.target := by
    rintro ⟨s,x⟩ ⟨⟨hs,hs'⟩,hx⟩
    change b < s at hs
    change s ≤ T at hs'
    change ‖x‖ < 4-5*(T-s) at hx
    exact ht ⟨⟨⟨hb.1.trans hs.le,hs'⟩,⟨(le_max_right _ _).trans_lt hs,by dsimp; linarith⟩⟩,
      mem_closedBall_zero_iff.mpr (by dsimp; linarith)⟩
  have hc : ContinuousOn C.e.symm D := C.continuous_inv.mono hd
  have htarget (z : Model) (hz : z ∈ D) : coordinates t f.Y (C.e.symm z) = z := by
    rw [← hC,C.e.right_inv (hd hz)]
  have heq (x : X) (hx : ‖x‖ < 4) : C.e.symm (T,x) = pstar x := by
    have hh := mem_closedBall_zero_iff.mpr hx.le
    have h₀ : C.e (pstar x) = (T,x) := (congrFun hC _).trans (cap.labels x hh)
    exact (congrArg C.e.symm h₀.symm).trans (C.e.left_inv (hK ⟨x,hh,rfl⟩))
  let η := fun z => f.Y (C.e.symm z) 0
  have hη : ContinuousOn η D := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
    (f.solution.smooth.continuous.comp_continuousOn hc)
  have hmem : MapsTo C.e.symm D W := fun _ hz => hW (C.e.map_target (hd hz))
  refine ⟨b,C.e.symm,η,⟨⟨hc,hη,fun z hz => congrArg Prod.fst (htarget z hz),?_⟩,
    ⟨W,hw,hmem⟩,?_⟩,hb,heq,fun _ hz => strict_subset (hmem hz).2⟩
  · intro z hz
    have hh : Einstein.spacePart (f.Y (C.e.symm z)) = z.2 := congrArg Prod.snd (htarget z hz)
    exact (Einstein.point_spacePart _).symm.trans (congrArg (Einstein.point (η z)) hh)
  · intro x hx
    have hh : ‖x‖ < 4 := by simpa [radius] using hx
    unfold η
    rw [heq x hh,cap.position x (mem_closedBall_zero_iff.mpr hh.le)]

end SmallGraph
end Curvature.Registration
