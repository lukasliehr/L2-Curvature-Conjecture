import Curvature.Optical.Massive.Data
import Curvature.Optical.Massive.Blocks

/-!
# Constant projections in the parallel lists

For `st:fd112-2:face` the real entries of each complex summand
are doubled. Every projection is still spatially parallel for the
actual family, and a single endomorphism represents it at every
time and place. A differentiated type keeps the full derivative slot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Heat.Parameter (Time)
open Massive (Family Projection Ambient)
open Massive.Projection (flatten doubled)
open Massive.Slot (more)

variable {C₀ h η s : ℝ} {ι : Type*} [Fintype ι]

structure ListType (F : Family C₀ h η s) (a b : ι → ℕ) where
  bundle : F.Bundle a b
  fixed : ∀ t r x y, (bundle t).P x = (bundle r).P y

namespace ListType

variable {F : Family C₀ h η s} {a b : ι → ℕ} (T : ListType F a b)

def project := (T.bundle ⟨0,left_mem_Icc.mpr F.time.1.le⟩).P 0

theorem project_eq (t : Time s) (x : X) : T.project = (T.bundle t).P x := T.fixed _ _ _ _

theorem idem (u : Ambient a b) : T.project (T.project u) = T.project u :=
  (T.bundle _).idem 0 u

theorem symmetric (u v : Ambient a b) : ⟪T.project u,v⟫_ℝ = ⟪u,T.project v⟫_ℝ :=
  (T.bundle _).symm 0 u v

theorem bound (u : Ambient a b) : ‖T.project u‖ ≤ ‖u‖ := (T.bundle _).norm_le 0 u

theorem mem (t : Time s) (x : X) (u : Ambient a b) :
    u ∈ (T.bundle t).fibre x ↔ T.project u = u := by
  rw [T.project_eq t x]
  exact (T.bundle t).mem

theorem valid (q : Massive.Mode) (f : Time s × X → Ambient a b) :
    F.Valid T.bundle q f ↔
      AEStronglyMeasurable f ((Hodge.intervalMeasure s).prod volume) ∧
      Massive.Required q (fun t => MemLp (fun x => f (t,x)) 2 (F.slice t).area) ∧
      Massive.Required q (fun t => ∀ᵐ x ∂volume, T.project (f (t,x)) = f (t,x)) := by
  rw [F.valid_iff T.bundle]
  refine and_congr_right fun _ => and_congr_right fun _ => Massive.required_iff fun t => ?_
  exact eventually_congr (.of_forall fun x => by rw [T.project_eq t x])

def full (F : Family C₀ h η s) (a b : ι → ℕ) : ListType F a b where
  bundle t := Projection.full (F.leaf t) a b
  fixed _ _ _ _ := rfl

def traceFree (F : Family C₀ h η s) : ListType F (fun _ : Unit => 0) (fun _ => 2) where
  bundle t := Projection.traceFree (F.leaf t)
  fixed _ _ _ _ := rfl

def adjoin : ListType F a (more b) where
  bundle t := (T.bundle t).adjoin
  fixed t r x y := by
    apply ContinuousLinearMap.ext
    intro u
    refine Massive.Slot.col_ext a b fun i => ?_
    change Massive.Slot.col a b i ((T.bundle t).adjoinMap x u) =
      Massive.Slot.col a b i ((T.bundle r).adjoinMap y u)
    rw [Projection.adjoin_col,Projection.adjoin_col,T.fixed t r x y]

def sum {J : Type*} [Fintype J] {I : J → Type*} [∀ i, Fintype (I i)]
    (p q : ∀ j, I j → ℕ) (R : ∀ j, ListType F (p j) (q j)) :
    ListType F (flatten p) (flatten q) where
  bundle t := Projection.sum p q (fun j => (R j).bundle t)
  fixed t r x y := by
    apply ContinuousLinearMap.ext
    intro u
    refine PiLp.ext fun i => ?_
    exact congrArg (fun L : Ambient (p i.1) (q i.1) →L[ℝ] Ambient (p i.1) (q i.1) =>
      L (Projection.row p q i.1 u) i.2) ((R i.1).fixed t r x y)

def complex : ListType F (doubled a) (doubled b) := sum _ _ (fun _ : Fin 2 => T)

theorem split (t : Time s) (x : X) (u v : Ambient a b) :
    Projection.pair a b u v ∈ (T.complex.bundle t).fibre x ↔
      T.project u = u ∧ T.project v = v := by
  rw [← T.mem t x,← T.mem t x]
  exact (T.bundle t).complex_mem x u v

def scalars (F : Family C₀ h η s) := full F (fun _ : Fin 2 => 0) (fun _ => 0)
def covariant (F : Family C₀ h η s) (q : ℕ) := full F (fun _ : Unit => 0) (fun _ => q)
def block₁ (F : Family C₀ h η s) := (full F (fun _ : Fin 3 => 0) ![0,0,1]).complex

def order₂ : Bool → Unit → ℕ
  | false => fun _ => 2
  | true => fun _ => 1

def summand (F : Family C₀ h η s) : ∀ i, ListType F (fun _ : Unit => 0) (order₂ i)
  | false => traceFree F
  | true => covariant F 1

def block₂ (F : Family C₀ h η s) :=
  (sum (fun _ : Bool => fun _ : Unit => 0) order₂ (summand F)).complex

def extra₁ (F : Family C₀ h η s) := (block₁ F).adjoin
def extra₂ (F : Family C₀ h η s) := (block₂ F).adjoin

end ListType
end Curvature.Optical.Bootstrap
