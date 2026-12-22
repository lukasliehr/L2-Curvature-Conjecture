import Curvature.Optical.Bootstrap.Sharp.Degenerate.Size

/-!
# Sharp estimates at zero duration

For `st:a16-sharp:main`, read all fields on the prescribed initial
plane and its inverse square-root frame. Keep the area norms of w
and μ on that plane. Only integral norms and the prescribed zero
primitive and remainder vanish by the singleton convention.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (Leaf SlabField Slab ListSpace basis components)
open Angular (Sphere)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)
open Sobolev (Gradient)
open Resolvent (gradientWords)

variable {C : Cutoff} {p : Profiles} {K₀ h η : ℝ} (L : Leaf K₀ ⊤) {r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

def capList (F : Field r) (z : PlaneEvent) := L.list F z.2

def capGradient (n : X → ℝ) (F : Field r) (z : PlaneEvent) : Gradient 2 (ListSpace (0+r)) :=
  WithLp.toLp 2 fun i => L.derivative (n • L.list F) z.2 (L.e z.2 i)

local notation "Z" => (0 : PlaneEvent → Gradient 2 (ListSpace (0+r)))
local notation "F₀" => (0 : SlabField 0 (r+1))

structure ZeroCap (C : Cutoff) (p : Profiles) (n : X → ℝ) (F : Field r) : Prop where
  equation : Hodge.WeakTime 0 Z (capGradient L n F - Z)
  borel : Sharp.Interface.Borel (Slab.field (T := 0) F₀)
  coordinates : StronglyMeasurable (fun z => components basis 0 (r+1) (F₀ z))
  entries : (fun x => L.list (0 : Field (r+1)) x) = fun x => gradientWords (0+r) (Z (0,x))
  cap : (fun x => F₀ (0,x)) = (0 : Field (r+1))
  half : Planar.fractional L (1/2) (fun x => F₀ (0,x)) = 0
  bulk : eLpNorm Z 2 (slab 0) = 0
  mixed : Resolvent.mixed C 0 Z = 0
  heat : (∑' j, eLpNorm (fun _ : Time 0 => Blocks.output p L (0 : Heat.Parameter.Lists (0+(r+1))) j)
    2 (Hodge.intervalMeasure 0)) = 0

theorem zero_cap (C : Cutoff) (p : Profiles) (n : X → ℝ) (F : Field r) :
    ZeroCap L C p n F := by
  refine ⟨Degenerate.empty_derivative _,zero_borel 0 _,zero_strong _,?_,rfl,
    zero_fractional L _,Zero.bulk _ _,Resolvent.mixed_zero _ _ _,?_⟩
  · funext x
    simp [Sharp.Frame.Leaf.list]
  simp [Blocks.output]

def ZeroTime (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ) : Prop :=
  let B := (P.singleton rfl).branch σ w₀
  let L := Root.leaf (B.P z)
  let F := B.cap z
  B.Oriented z ∧ L.e = Root.frame (B.P z) ∧
  CapFields.Bounds (B.P z) F p η ∧ Sharp.time 0 = 0 ∧ slab 0 = 0 ∧
  Sharp.Q 0 (fun y => F.defect y.2) + Sharp.Q 0 (capList L F.kappaBar) +
    Sharp.Q 0 (capList L F.χ) + Sharp.Q 0 (capList L F.zeta) +
      CapFields.area (B.P z) F p ≤ ENNReal.ofReal (K₀^((3:ℝ)/2)*η) ∧
  WindowControl (capBlocks p L F.w) (Blocks.intrinsic p L F.w) ∧
  WindowControl (capBlocks p L (scalar F.mass)) (Blocks.intrinsic p L (scalar F.mass)) ∧
  ZeroCap L C p F.n F.χ ∧ ZeroCap L C p F.n F.zeta

theorem zero_time (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    ZeroTime P σ w₀ z := by
  let B := (P.singleton rfl).branch σ w₀
  let L := Root.leaf (B.P z)
  let F := B.cap z
  obtain ⟨hw,hm⟩ := singleton_windows P σ w₀ z
  obtain ⟨_,_,hb,hc,hμ⟩ := Degenerate.cap P σ w₀ z
    (fun y => F.defect y.2) (capList L F.kappaBar) (capList L F.zeta) (capList L F.χ)
    (capGradient L F.n F.χ) (capGradient L F.n F.zeta)
  exact ⟨((P.singleton rfl).bounds σ w₀ z).oriented,rfl,hc,Zero.time,hμ,hb,
    hw,hm,zero_cap L C p _ _,zero_cap L C p _ _⟩

end Curvature.Optical.Bootstrap.SharpEstimate
