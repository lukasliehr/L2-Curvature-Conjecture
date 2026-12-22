import Curvature.Optical.Bootstrap.Frame
import Curvature.Optical.Bootstrap.Face.Types
import Curvature.Optical.Planar.Bands.Fourier
import Curvature.Sharp.Single.Primitive

/-!
# Small faces for the sharp estimates

Definition `st:fd112-2:face`. Only the sum of the two small parameters
is tested in addition to the selected positive prefix. The moving
frame, massive family, and two profiles are the ones already fixed.
The Besov norm of a primitive uses the essential time supremum.
The heat sum at every time retains the specified area classes.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time Lists)
open Angular (Sphere Space)
open Massive (Family Projection Ambient Admissible)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {q : ℕ}

def threshold (K₀ : ℝ) := (2 * massiveCost K₀)⁻¹

theorem threshold_range (hk : 1 ≤ K₀) : threshold K₀ ∈ Ioc 0 1 := by
  have hh := (constants hk).2.2.2.2
  exact ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩

structure SmallFace (C : Cutoff) (p : Profiles) (K₀ h η s : ℝ)
    extends Selection C p K₀ h η s where
  small : h + η ≤ threshold K₀

namespace SmallFace

variable (A : SmallFace C p K₀ h η s)

def family := A.massive.family A.small
def comparison := A.massive.comparison A.small

theorem family_joint : Sharp.Bands.Joint A.family.leaf := A.family.joint

theorem slice_metric (t : Time s) (x : X) :
    (A.family.slice t).g x = A.setting.γ (t,x) := rfl

theorem slice_frame (t : Time s) : (A.family.slice t).e = A.setting.e t := rfl

theorem cap_frame (x : X) :
    (A.family.slice ⟨0,left_mem_Icc.mpr A.duration.le⟩).e x = Root.frame (A.B.P₀ A.z) x :=
  A.initial x

abbrev H := A.setting.h
abbrev w := A.setting.w
abbrev v := A.setting.v
abbrev tau := A.setting.τ
abbrev tauBar := A.setting.τBar
abbrev HBar : SlabField 0 2 := fun z =>
  A.setting.χBar z - ((1/2:ℝ) * A.tauBar z) • A.setting.metric z
abbrev mass := A.B.mass A.z

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def besov (_A : SmallFace C p K₀ h η s) (u : PlaneEvent → V) :=
  Planar.Bands.realFourier C ⊤ s u

def primitive (_A : SmallFace C p K₀ h η s) (u : PlaneEvent → V) := Sharp.primitive s u

theorem besov_eq (u : PlaneEvent → V) :
    A.besov u = ∑' j, eLpNorm
      (fun t => Sharp.realProject C j (Fourier.ProductL2.slice volume u t)) ⊤ (time s) := rfl

omit [FiniteDimensional ℝ V] in
theorem primitive_eq (u : PlaneEvent → V) {x : X} {t : ℝ} (ht : t ∈ Icc 0 s)
    (hu : Sharp.majorant s u x < ⊤) :
    A.primitive u (t,x) = ∫ r in Icc 0 t, u (r,x) := Sharp.primitive_eq_volume ht hu

variable {f : Time s × X → ListSpace q} {u : Time s → Lists q}

theorem bulk (hu : Admissible .two f u) (hb : StronglyMeasurable f) :
    A.family.Y p .two f = A.comparison.P0 p f :=
  A.massive.P0_eq A.small p hu hb

theorem all_times (hu : Admissible .sup f u) :
    A.family.Y p .sup f = A.comparison.B0 p f :=
  A.massive.B0_eq A.small p hu

theorem area_blocks (hu : Admissible .sup f u) :
    A.family.Y p .sup f = ∑' j, ⨆ t, ‖A.family.areaBlock p u j t‖ₑ :=
  (A.family.Y_eq p hu).trans (A.family.Yq_sup p u)

end SmallFace
end Curvature.Optical.Bootstrap
