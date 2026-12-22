import Curvature.Optical.Bootstrap.Frame.Presentation
import Curvature.Optical.Bootstrap.Energy
import Curvature.Optical.CutTrace.Positive.Controlled

/-!
# Planar conditions and half-order energy on a selected face

Enlarge the comparison index while preserving the original metric,
matrix and frame. On the initial slice the unrestricted graph of
the prefix and the framed graph have equal half-order sizes.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ spatialField)
open Heat (Profiles)
open Angular (Sphere Space)
open Planar (Geometry strip)
open ParallelFrame (boundCost)

variable {K₀ η s h K J : ℝ} {p : Profiles} {C : Cutoff} {q : ℕ}

def promoted (P : Geometry K s) (hK : K ≤ J) : Geometry J s where
  time := P.time
  P t := enlarge (P.P t) hK
  metric := P.metric
  B := P.B
  connection := P.connection
  compatible := P.compatible
  e := P.e
  smooth := P.smooth
  ortho := P.ortho
  parallel := P.parallel
  bound := P.bound.trans (ENNReal.ofReal_le_ofReal hK)

theorem promoted_coordinates (P : Geometry K s) (hK : K ≤ J) (hc : P.Coordinates) :
    (promoted P hK).Coordinates := by
  have hh := ENNReal.ofReal_le_ofReal hK
  exact ⟨fun _ ht => (hc.density _ ht).trans hh,hc.vectors.trans hh,hc.initial.trans hh⟩

def planarCost (K₀ : ℝ) := boundCost (broadCost K₀) (ratio K₀)

theorem one_le_planarCost (K₀ : ℝ) : 1 ≤ planarCost K₀ :=
  ParallelFrame.one_le_boundCost _ (one_le_ratio _)

def traceCost (K₀ : ℝ) := max (4*planarCost K₀) (10*K₀)

theorem planar_le_traceCost (K₀ : ℝ) : planarCost K₀ ≤ traceCost K₀ :=
  (le_mul_of_one_le_left (zero_le_one.trans (one_le_planarCost K₀))
    (by norm_num : (1:ℝ) ≤ 4)).trans (le_max_left _ _)

theorem one_le_traceCost (K₀ : ℝ) : 1 ≤ traceCost K₀ :=
  (one_le_planarCost _).trans (planar_le_traceCost _)

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

theorem initial_fractional (D : Slab K s) (F : SlabField 0 q)
    (P : Leaf J ⊤) (hg : (D.P 0).g = P.P.g) (he : D.e 0 = P.e)
    (hf : Planar.fractional P (1/2) (fun y => F (0,y)) < ⊤) :
    D.fractional (1/2) F D.initialTime =
      Planar.fractional P (1/2) (fun y => F (0,y)) := by
  let L := D.leaves D.initialTime
  let f := fun y => F (0,y)
  have heq := same_graph L P hg he f (1/2)
  rw [← heq] at hf ⊢
  have hm : MemLp (L.list f) 2 L.P.μ := by
    by_contra hn
    rw [Planar.fractional_outside _ _ _ hn] at hf
    exact lt_irrefl _ hf
  have ha : Sharp.Interface.admissible D.leaves (Slab.field F) D.initialTime := hm
  have he' : Sharp.Interface.input D.leaves (Slab.field F) D.initialTime = hm.toLp _ :=
    Lp.ext ((Sharp.Interface.input_ae _ _ ha).trans hm.coeFn_toLp.symm)
  rw [Slab.fractional,if_pos ha,Planar.fractional,dif_pos hm,he']

namespace Selection

variable (A : Selection C p K₀ h η s)

def planar := promoted A.broad.planar (planar_le_traceCost K₀)

theorem coordinates : A.planar.Coordinates :=
  promoted_coordinates _ _ A.broad.planar_coordinates

theorem metric (z : PlaneEvent) (hz : z ∈ strip s) :
    (A.planar.P z.1).g z.2 = A.setting.γ z := A.broad.P_g hz.1 _

theorem energy {F : SlabField 0 q} (hs : Smooth s F) :
    A.setting.energy (A.setting.list F) = A.planar.energy F :=
  energy_eq _ _ A.metric (fun _ _ => rfl) (fun _ _ => rfl) A.coordinates hs

theorem planar_bulk (F : SlabField 0 q) :
    A.planar.two (A.planar.Dt F) + A.planar.two (spatialField
      (A.planar.toSlab A.coordinates.density) F) + A.planar.two F = A.broad.E₁ F := by
  have hh {r : ℕ} (G : SlabField 0 r) : A.planar.two G = A.broad.bulk G :=
    eLpNorm_congr_ae (A.broad.planar_ae G)
  rw [hh,hh,hh]
  rfl

theorem planar_energy {F : SlabField 0 q} (hs : Smooth s F)
    (hf : A.B.FieldBound A.z η F) :
    A.planar.energy F = A.broad.E₁ F + CapFields.half (A.B.P₀ A.z) (fun y => F (0,y)) := by
  let D := A.planar.toSlab A.coordinates.density
  have hi := initial_fractional D F (Root.leaf (A.B.P₀ A.z)) A.cap_metric (funext A.initial)
    (hf.2.trans_lt ENNReal.ofReal_lt_top)
  rw [A.planar.energy_classical A.coordinates.density hs,← A.planar_bulk]
  change _ + D.fractional (1/2) F D.initialTime = _
  rw [hi]
  rfl

theorem energy_bound {F : SlabField 0 q} (hs : Smooth s F) (hf : A.B.FieldBound A.z η F) :
    A.planar.energy F ≤ ENNReal.ofReal (2*K₀*η) := by
  rw [A.planar_energy hs hf,mul_assoc,two_mul,ENNReal.ofReal_add
    (mul_nonneg (zero_le_one.trans A.input.one) A.positive.le)
    (mul_nonneg (zero_le_one.trans A.input.one) A.positive.le)]
  exact add_le_add hf.1 hf.2

theorem defect_smooth : Smooth s (scalarField A.setting.defect) := by
  intro i j
  simp only [scalarField,Tensor.scalar_component,LinearEquiv.apply_symm_apply]
  exact fun _ hz => (A.setting.defect_ext hz).regular hz

theorem full_energy {F : SlabField 0 q} (hq : q ≤ 2) (hs : Smooth s F)
    (hf : A.B.FieldBound A.z η F) :
    A.setting.energy (A.setting.list F) + A.broad.cap F 2 + A.broad.cap F 4 ≤
      ENNReal.ofReal ((K₀ + fieldCost K₀)*η) := by
  have h₀ := zero_lt_one.trans_le A.input.one
  have hn := A.positive
  have hq' := h₀.trans_le (le_fieldCost h₀)
  rw [A.energy hs,A.planar_energy hs hf,add_comm (A.broad.E₁ F),
    add_assoc,add_assoc,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hf.2 (by rw [← add_assoc]; exact A.bounds.ordinary A.input.size hq hf)

end Selection
end Curvature.Optical.Bootstrap
