import Curvature.Optical.Bootstrap.Frame

/-!
# Degenerate prefixes and their initial slices

For `st:fd112-2:zero` retain the given initial derivatives and all
branch data. On a positive interval only the numerical allowance
on the energy bounds is enlarged to select the parallel frame.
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

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} {σ : Sign} {w₀ : Sphere}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem promote {B : Branch K₀ s σ w₀} {z : ℝ} (hk : 1 ≤ K₀)
    (b : B.Bounds z p h 0) : B.Bounds z p h 1 := by
  have he : ENNReal.ofReal (K₀*0) ≤ ENNReal.ofReal (K₀*1) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left zero_le_one (zero_le_one.trans hk))
  exact ⟨b.oriented,⟨b.cap.coordinate.trans he,b.cap.half.trans he,b.cap.blocks.trans he⟩,
    b.continuous,b.chi.trans he,b.zeta.trans he,b.kappa.trans he,b.kappaBar.trans he,
    b.defect.trans he,b.kP.trans he,b.strong_chi.trans he,b.strong_zeta.trans he,b.flux.trans he,
    b.lapse.trans he,b.rays⟩

def unit (P : Prefix C p K₀ h 0 s) (hs : 0 < s) : Prefix C p K₀ h 1 s where
  one := P.one
  ray := P.ray
  size := ⟨zero_le_one,le_rfl⟩
  time := P.time
  positive t := {
    branch := (P.positive t).branch
    lapse := (P.positive t).lapse
    metric := (P.positive t).metric
    orientation := (P.positive t).orientation
    bounds := fun i w z => promote P.one ((P.positive t).bounds i w z) }
  singleton e := (hs.ne e.symm).elim

def select (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    Selection C p K₀ h 1 s := ⟨unit P hs,hs,zero_lt_one,σ,w₀,z⟩

theorem select_branch (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    (select P hs σ w₀ z).B = (P.positive hs).branch σ w₀ := rfl

theorem select_bounds (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    ∀ a, (select P hs σ w₀ z).B.Bounds a p h 0 := (P.positive hs).bounds σ w₀

theorem scale_eq (hk : 1 ≤ K₀) (η : ℝ) : √K₀ * (K₀*η) = K₀^((3:ℝ)/2) * η := by
  rw [← mul_assoc,Real.sqrt_eq_rpow,show (3:ℝ)/2 = (1:ℝ)/2 + 1 by norm_num,
    Real.rpow_add_one (zero_lt_one.trans_le hk).ne']

theorem zero_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Hodge.WeakTime s (0 : PlaneEvent → E) 0 :=
  ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩

theorem empty_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PlaneEvent → E) : Hodge.WeakTime 0 (0 : PlaneEvent → E) (F - 0) := by
  refine Sobolev.HasWeakDeriv.congr zero_derivative EventuallyEq.rfl ?_
  rw [← Sharp.slab_open,Zero.slab]
  simp [Filter.EventuallyEq]

/-- All four ray terms vanish independently of the chosen extensions
of the classical cap entries to total functions. -/
theorem singleton (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ)
    (d : PlaneEvent → ℝ) (k ζ : PlaneEvent → ListSpace 1) (χ : PlaneEvent → ListSpace 2) :
    let B := (P.singleton rfl).branch σ w₀
    Sharp.Q 0 d + Sharp.Q 0 k + Sharp.Q 0 χ + Sharp.Q 0 ζ +
      CapFields.area (B.P z) (B.cap z) p ≤ ENNReal.ofReal (K₀^((3:ℝ)/2)*η) := by
  dsimp only
  rw [Zero.ray,Zero.ray,Zero.ray,Zero.ray,zero_add,zero_add,zero_add,zero_add,← scale_eq P.one]
  exact ((P.singleton rfl).bounds σ w₀ z).cap.area_bound

end Curvature.Optical.Bootstrap.Degenerate
