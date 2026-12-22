import Curvature.Sharp.Frame
import Curvature.Sharp.Interface
import Curvature.Sharp.Euclidean.Energy

/-!
# Coordinate hypotheses and norms of horizontal tensors

Definition 23.34 (`st:sharp-b:planar-norms`). Use the given metric
time connection. The time and spatial terms use coordinate product
measure. The trace uses the closed graph on the initial metric plane.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

open SlabField (coordinate)
open Sobolev (L2Class axis)

variable {K T t : ℝ} {p q : ℕ}

local notation "D" => Set.prod (Icc (0:ℝ) T) (univ : Set X)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

def spatialField (A : Slab K T) (F : SlabField p q) : SlabField p (q+1) :=
  fun z => spatialGradient (A.P z.1) (fun y => F (z.1,y)) z.2

theorem gradient_insert (A : Slab K T) (F : SlabField p q) (z : ℝ × X) (v : X) :
    Tensor.insert 0 v (spatialField A F z) = spatial (A.P z.1) (fun y => F (z.1,y)) z.2 v :=
  spatial_insert _ _ _ _

namespace Slab

variable (A : Slab K T)

def coordSup (a : Fin 2) : ℝ≥0∞ :=
  ⨆ z ∈ D, ‖A.magnitude (coordinate a) z‖ₑ

def initialMultiplier (a b : Fin 2) (x : X) : ℝ :=
  (A.P 0).g x (basis a) (A.e 0 x b)

def multiplierSum : ℝ≥0∞ :=
  ∑ a, ∑ b, eLpNorm (fderiv ℝ (A.initialMultiplier a b)) 2 volume

def coordinateSum (C : TimeConnection A) : ℝ≥0∞ :=
  ∑ a, (A.coordSup a + A.mixed 2 ⊤ (Frame.spatialField A (coordinate a)) +
    A.mixed 2 ⊤ (C.D (coordinate a)))

structure CoordinateBounds (C : TimeConnection A) : Prop where
  coordinates : A.coordinateSum C ≤ ENNReal.ofReal K
  initial : A.multiplierSum ≤ ENNReal.ofReal K

def leaves (t : Heat.Parameter.Time T) := A.leaf t t.property

def initialTime : Heat.Parameter.Time T := ⟨0,left_mem_Icc.mpr A.time.1.le⟩

def field (F : SlabField p q) : Interface.Field T p q := fun z => F (z.1,z.2)

theorem entries_eq (F : SlabField p q) (t : Heat.Parameter.Time T) (x : X) :
    Interface.entries A.leaves (field F) (t,x) = A.entries F (t,x) := rfl

open scoped Classical in
/-- A non-square-integrable slice has infinite norm even though the
representative convention supplies the zero pivot element there. -/
def fractional (s : ℝ) (F : SlabField p q) (t : Heat.Parameter.Time T) : ℝ≥0∞ :=
  if Interface.admissible A.leaves (field F) t then
    ((A.leaves t).pair (p+q)).size s (Interface.input A.leaves (field F) t)
  else ⊤

def energy (C : TimeConnection A) (F : SlabField p q) : ℝ≥0∞ :=
  A.two (C.D F) + A.two (Frame.spatialField A F) + A.two F + A.fractional (1/2) F A.initialTime

def listEnergy (F : SlabField p q) := Euclidean.energy T (A.entries F)

def listMultiplier (F : SlabField p q) := Euclidean.M T (A.entries F)

theorem fractional_outside (s : ℝ) (F : SlabField p q) (t : Heat.Parameter.Time T)
    (h : ¬MemLp (fun x => A.entries F (t,x)) 2 volume) : A.fractional s F t = ⊤ :=
  by
    rw [fractional,if_neg]
    exact fun ha => h ((Interface.admissible_iff A.leaves (field F) t).mp ha)

theorem fractional_eq (s : ℝ) (F : SlabField p q) (t : Heat.Parameter.Time T)
    (h : MemLp (fun x => A.entries F (t,x)) 2 volume) :
    A.fractional s F t =
      ((A.leaves t).pair (p+q)).size s
        (((A.leaves t).read (p+q)).symm (h.toLp _)) := by
  have ha := (Interface.admissible_iff A.leaves (field F) t).mpr h
  have he : Interface.lists A.leaves (field F) t = h.toLp _ :=
    Lp.ext ((Interface.lists_ae A.leaves (field F) ha).trans h.coeFn_toLp.symm)
  rw [fractional,if_pos ha,Interface.input,he]

/-- Insert the metric dual of Zₐ before all old covariant indices. -/
def Y (a : Fin 2) (F : SlabField p q) : SlabField p (q+1) :=
  fun z => (Tensor.components basis p (q+1)).symm fun ij =>
    (A.P z.1).g z.2 (basis a) (basis (ij.2 0)) *
      Tensor.components basis p q (F z) (ij.1,Fin.tail ij.2)

theorem Y_component (a : Fin 2) (F : SlabField p q) (z : ℝ × X) (I : Word p) (J : Word (q+1)) :
    Tensor.components basis p (q+1) (A.Y a F z) (I,J) =
      (A.P z.1).g z.2 (basis a) (basis (J 0)) * Tensor.components basis p q (F z) (I,Fin.tail J) :=
  by rw [Y,LinearEquiv.apply_symm_apply]

theorem Y_insert (a : Fin 2) (F : SlabField p q) (z : ℝ × X) (v : X) :
    Tensor.insert 0 v (A.Y a F z) = (A.P z.1).g z.2 (basis a) v • F z := by
  apply (Tensor.components basis p q).injective
  funext ⟨I,J⟩
  rw [Tensor.insert_first,map_smul,Pi.smul_apply,smul_eq_mul]
  simp only [A.Y_component,Fin.cons_zero,Fin.tail_cons,← mul_assoc,← Finset.sum_mul]
  congr 1
  conv_rhs => rw [← basis.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

theorem Y_smooth (a : Fin 2) {F : SlabField p q} (hf : Smooth T F) :
    Smooth T (A.Y a F) := by
  intro I J
  simp only [A.Y_component]
  exact ((A.metric.clm_apply contDiffOn_const).clm_apply contDiffOn_const).mul (hf _ _)

end Slab
end Curvature.Sharp.Frame
