import Curvature.Optical.Bootstrap.Degenerate.Norms
import Curvature.Optical.Bootstrap.Degenerate.Positive

/-!
# Degenerate optical prefixes

Lemma `st:fd112-2:zero`. The two alternatives have different
geometries. On the singleton, arbitrary total representatives of
the cap fields have zero ray and bulk norms. Every gradient source
on the empty open slab agrees there with the derivative of zero.
For positive length and zero size use the frame from the promoted
prefix and identify the zero gradients by the weighted weak tests.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Degenerate

open Sharp (X Cutoff time slab openSlab)
open Sharp.Frame (Leaf SlabField ListSpace)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem cap (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ)
    (d : PlaneEvent → ℝ) (k ζ : PlaneEvent → ListSpace 1) (χ : PlaneEvent → ListSpace 2)
    (gχ : PlaneEvent → Hodge.Gradient ℝ 2) (gζ : PlaneEvent → Hodge.Gradient ℝ 1) :
    let B := (P.singleton rfl).branch σ w₀
    Hodge.WeakTime 0 0 (gχ - 0) ∧ Hodge.WeakTime 0 0 (gζ - 0) ∧
    Sharp.Q 0 d + Sharp.Q 0 k + Sharp.Q 0 χ + Sharp.Q 0 ζ +
      CapFields.area (B.P z) (B.cap z) p ≤ ENNReal.ofReal (K₀^((3:ℝ)/2)*η) ∧
    CapFields.Bounds (B.P z) (B.cap z) p η ∧ Sharp.slab 0 = 0 :=
  ⟨empty_derivative gχ,empty_derivative gζ,singleton P σ w₀ z d k ζ χ,
    ((P.singleton rfl).bounds σ w₀ z).cap,Zero.slab⟩

def six (A : Selection C p K₀ h η s) (L : Hodge.Comparison A.setting) :=
  Sharp.Q s (A.setting.list (scalarField A.setting.defect)) +
    Sharp.Q s (A.setting.list A.setting.kappaBar) +
    Sharp.Q s (A.setting.list A.setting.χ) + Sharp.Q s (A.setting.list A.setting.zeta) +
    L.B0 p (fun y : Time s × X => A.setting.list A.setting.w (y.1,y.2)) +
    L.B0 p (fun y : Time s × X => A.setting.list (scalarField (A.B.mass A.z)) (y.1,y.2))

theorem positive (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    let A := select P hs σ w₀ z
    A.B = (P.positive hs).branch σ w₀ ∧
    A.setting.WeakGradient (A.setting.list (fun y => A.setting.n y • A.setting.χ y)) 0 ∧
    A.setting.WeakGradient (A.setting.list (fun y => A.setting.n y • A.setting.zeta y)) 0 ∧
    Hodge.WeakTime s (0 : PlaneEvent → Hodge.Gradient ℝ 2) (0-0) ∧
    Hodge.WeakTime s (0 : PlaneEvent → Hodge.Gradient ℝ 1) (0-0) ∧
    Nonempty (Hodge.Comparison A.setting) ∧
    ∀ L : Hodge.Comparison A.setting, six A L ≤ ENNReal.ofReal (K₀^((3:ℝ)/2)*0) := by
  let A := select P hs σ w₀ z
  obtain ⟨hχ,hζ,hk,hd,_,hw,hm⟩ := vanish A (select_bounds P hs σ w₀ z)
  refine ⟨rfl,spatial A hχ,spatial A hζ,by rw [sub_zero]; exact zero_derivative,
    by rw [sub_zero]; exact zero_derivative,⟨Energy.comparison A.setting A.planar A.metric⟩,?_⟩
  intro L
  change six A L ≤ _
  rw [six,ray (scalar_entries A hd),ray (entries A hk),ray (entries A hχ),ray (entries A hζ),
    blocks A L (entries A hw),blocks A L (scalar_entries A hm)]
  simp

end Curvature.Optical.Bootstrap.Degenerate
