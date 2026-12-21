import Curvature.Graph.Labels.Basic
import Curvature.WaveAtlas.Construction

/-!
# The time interval for the fixed strip

The minimum uses the actual collar length, wave existence time,
label radius, outer radius and common first derivative cap. Neither
the family member nor a derivative order occurs in this choice.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Strip
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    (Z : Plan L Λ M)

def width := (1/4:ℝ) * min Z.c.a (min Z.c.aW
  (min (r/(8*Z.c.C)) (min (Z.params.R'/(2*Z.c.C)) (1/Z.c.C))))

def times := Icc (-width Z) (width Z)

theorem positive : 0 < width Z := by
  have ha := Z.c.a_pos
  have hw := Z.c.positive
  have hr := L.r_mem.1
  have hc := zero_lt_one.trans_le Z.c.C_ge
  have hR := Z.params.end_pos
  unfold width
  positivity

theorem bounds :
    width Z ≤ Z.c.a/4 ∧ width Z ≤ Z.c.aW/4 ∧
    Z.c.C * width Z ≤ r/32 ∧ Z.c.C * width Z ≤ Z.params.R'/8 ∧
    Z.c.C * width Z ≤ 1/4 := by
  have hc := zero_lt_one.trans_le Z.c.C_ge
  have he : 4*width Z ≤ min Z.c.a (min Z.c.aW
      (min (r/(8*Z.c.C)) (min (Z.params.R'/(2*Z.c.C)) (1/Z.c.C)))) := by
    unfold width
    rw [← mul_assoc,show (4:ℝ)*(1/4)=1 by norm_num,one_mul]
  simp only [le_min_iff] at he
  obtain ⟨ha,hw,hr,hR,hc'⟩ := he
  rw [le_div_iff₀ (by positivity)] at hr hR hc'
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem zero_mem : (0:ℝ) ∈ times Z := ⟨neg_nonpos.mpr (positive Z).le,(positive Z).le⟩

theorem time_mem {t : ℝ} (ht : t ∈ times Z) : t ∈ Ioo (-Z.c.a) Z.c.a := by
  constructor <;> linarith [ht.1,ht.2,Z.c.a_pos,(bounds Z).1]

theorem time_extended {t : ℝ} (ht : t ∈ times Z) : t ∈ Ioo (-(2*Z.c.a)) (2*Z.c.a) := by
  constructor <;> linarith [ht.1,ht.2,Z.c.a_pos,(bounds Z).1]

theorem time_flow {t : ℝ} (ht : t ∈ times Z) : t ∈ Ioo (-Z.c.T) Z.c.T := by
  constructor <;> linarith [ht.1,ht.2,Z.c.a_pos,(bounds Z).1,Z.c.twice_lt]

abbrev Index := Labels.Index Z.selection

def key (i : Index Z) : Z.D.Label := i.map Subtype.val

theorem same_label (i : Index Z) : Z.D.ψ (key Z i) = Labels.label Z.selection i := by
  cases i <;> rfl

theorem contained (i : Index Z) :
    (Labels.extended Z.selection i : Set X) ⊆ Z.D.extent (key Z i) := by
  cases i with
  | none =>
    exact fun _ hx => lt_trans (show Z.params.R' < 3*Z.params.R'-1 by
      linarith [Z.params.R_ge,Z.params.end_ge]) hx
  | some _ => exact (WaveAtlas.ball_eq _).symm.le

theorem source (i : Index Z) {x : X} (hx : x ∈ Labels.extended Z.selection i) :
    (Labels.label Z.selection i).symm x ∈ Z.D.domain (key Z i) := by
  rw [WaveAtlas.Assignments.domain,same_label]
  have ht := Labels.extended_target Z.selection i hx
  exact ⟨(Labels.label Z.selection i).map_target ht,by
    rw [mem_preimage,(Labels.label Z.selection i).right_inv ht]
    exact contained Z i hx⟩

end Curvature.Graph.Strip
