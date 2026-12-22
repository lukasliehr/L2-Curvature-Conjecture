import Curvature.Optical.Bootstrap.Sharp.Degenerate.Energy
import Curvature.Optical.Bootstrap.Sharp.Degenerate.Heat
import Curvature.Optical.Bootstrap.Sharp.Windows
import Curvature.Optical.Bootstrap.Resolvent.Data

/-!
# Sharp estimates on a positive interval at zero size

In `st:a16-sharp:main`, promoting the size to one selects the frame
on exactly the same branch. The vanishing argument uses the original
hypotheses at every level. The classical weighted gradient in that
frame vanishes on the closed strip, including both caps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (SlabField Slab ListSpace basis components)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Sobolev (Gradient)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad row)
open Resolvent (gradientWords)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : Selection C p K₀ h η s)
    {r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

/-- The weighted gradient on the selected frame does not require the
smallness hypothesis of a massive inverse. -/
def selectedGradient (u : PlaneEvent → ListSpace r) := grad A.setting (A.setting.n • u)

theorem selectedGradient_eq (a : SmallFace C p K₀ h η s) (u : PlaneEvent → ListSpace r) :
    selectedGradient a.toSelection u = Resolvent.gradient a u := rfl

theorem selectedGradient_zero {u : PlaneEvent → ListSpace r}
    (hu : EqOn u 0 (Planar.strip s)) :
    EqOn (selectedGradient A u) 0 (Planar.strip s) := by
  intro z hz
  have he (y : X) : (A.setting.n • u) (z.1,y) = 0 := by
    rw [Pi.smul_apply',hu (show (z.1,y) ∈ Planar.strip s from ClosedData.mem hz.1),Pi.zero_apply,smul_zero]
  apply PiLp.ext
  intro i
  change row A.setting (A.setting.n • u) i z = 0
  rw [row,funext he,fderiv_const_apply,zero_apply,show (A.setting.n • u) z = 0 from he z.2,
    Hodge.Components.action_zero,sub_zero]

local notation "N" => (0+r)
local notation "Z" => (0 : PlaneEvent → Gradient 2 (ListSpace N))
local notation "T" => (0 : SlabField 0 (r+1))

structure ZeroField (L : Hodge.Comparison A.setting) (F : SlabField 0 r) : Prop where
  gradient : EqOn (selectedGradient A (A.setting.list F)) 0 (Planar.strip s)
  equation : Hodge.WeakTime s Z (selectedGradient A (A.setting.list F) - Z)
  borel : Sharp.Interface.Borel (Slab.field («T» := s) T)
  coordinates : StronglyMeasurable (fun z => components basis 0 (r+1) (T z))
  entries : A.planar.entries T = gradientWords N ∘ Z
  mem : MemLp Z 2 (slab s)
  time : Planar.WeakTime s A.planar.B T 0
  space : Planar.WeakSpace s A.planar.P T 0
  initial : (zeroBulk A.planar (r+1)).initial =ᵐ[volume] 0
  trace : ∀ t ∈ Icc 0 s, (zeroBulk A.planar (r+1)).value t = (zeroData A.setting (N+1)).value t
  cap : (zeroBulk A.planar (r+1)).trace = 0
  size : A.setting.energy (gradientWords N ∘ Z) = 0
  energy : A.planar.energy T = A.setting.energy (gradientWords N ∘ Z)
  mixed : Resolvent.mixed C s Z = 0
  heat : L.P0 p (restrict s (gradientWords N ∘ Z)) = 0
  planar : Planar.Bands.P₂ p (A.planar.toSlab A.coordinates.density) T =
    L.P0 p (restrict s (gradientWords N ∘ Z))

theorem zero_field (L : Hodge.Comparison A.setting) {F : SlabField 0 r}
    (hf : EqOn F 0 (Planar.strip s)) : ZeroField A L F := by
  have hh := selectedGradient_zero A (Degenerate.entries A hf)
  have he : gradientWords N ∘ Z = 0 := funext fun _ => map_zero _
  have hn : A.setting.energy (gradientWords N ∘ Z) = 0 := by rw [he,zero_energy]
  have hb : L.P0 p (restrict s (gradientWords N ∘ Z)) = 0 := by
    rw [he]
    exact zero_heat p L _
  refine ⟨hh,?_,zero_borel s _,zero_strong _,(zero_entries A.planar _).trans he.symm,MemLp.zero,
    zero_time_derivative _ _,zero_space_derivative _ _,zero_initial _ _,
    fun _ ht => (zero_value _ _ ht).trans (zero_path _ _ ht).symm,zero_trace _ _,hn,
    (zero_planar_energy _ _).trans hn.symm,Resolvent.mixed_zero _ _ _,hb,
    (zero_planar_heat p _ _).trans hb.symm⟩
  rw [sub_zero]
  refine Sobolev.HasWeakDeriv.congr Degenerate.zero_derivative EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  exact (RaySup.mem_strip s).mono fun _ hz => (hh hz).symm

def ZeroSize (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) : Prop :=
  let A := Degenerate.select P hs σ w₀ z
  let L := Energy.comparison A.setting A.planar A.metric
  A.B = (P.positive hs).branch σ w₀ ∧
  (∀ x, A.setting.e 0 x = Root.frame (A.B.P₀ A.z) x) ∧
  Degenerate.six A L ≤ ENNReal.ofReal (K₀^((3:ℝ)/2)*0) ∧
  WindowControl (areaBlocks p L (A.setting.list A.setting.w))
    (L.B0 p (restrict s (A.setting.list A.setting.w))) ∧
  WindowControl (areaBlocks p L (A.setting.list (scalarField (A.B.mass A.z))))
    (L.B0 p (restrict s (A.setting.list (scalarField (A.B.mass A.z))))) ∧
  ZeroField A L A.setting.χ ∧ ZeroField A L A.setting.zeta

theorem zero_size (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    ZeroSize P hs σ w₀ z := by
  let A := Degenerate.select P hs σ w₀ z
  let L := Energy.comparison A.setting A.planar A.metric
  obtain ⟨hχ,hζ,_⟩ := Degenerate.vanish A (Degenerate.select_bounds P hs σ w₀ z)
  obtain ⟨hw,hm⟩ := zero_size_windows P hs σ w₀ z L
  exact ⟨rfl,A.initial,(Degenerate.positive P hs σ w₀ z).2.2.2.2.2.2 L,
    hw,hm,zero_field A L hχ,zero_field A L hζ⟩

end Curvature.Optical.Bootstrap.SharpEstimate
