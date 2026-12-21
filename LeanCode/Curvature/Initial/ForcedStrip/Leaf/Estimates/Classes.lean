import Curvature.Initial.ForcedStrip.Calculus
import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Initial.ForcedStrip.Phase.Image

/-!
# Cartesian Sobolev components on one leaf

Definition `st:initial-angular:setting`, (S4) and (P3). A Sobolev
class records one horizontal distribution per component. The
displayed size is the sum before taking any time norm. Smoothness
at the end leaves uses germs on the closed strip so the ambient
formulas for projected derivatives also apply there.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Norms (Horizontal componentsH)

abbrev Row (ι : Type*) (ρ : ℝ) := ι → Horizontal ρ

variable {ι : Type*} {ρ : ℝ}

def rowSize [Fintype ι] (u : Row ι ρ) : ℝ≥0∞ :=
  ∑ i, ‖u i‖ₑ

def Represents (F : Phase) (w : Sphere) (s : ℝ) (u : ι → Ambient → ℝ) (z : Row ι ρ) : Prop :=
  ∀ i, Norms.Represents (fun y => (F.pullScalar w (u i) s y : ℂ)) (z i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth (F : Phase) (w : Sphere) (s : ℝ) (u : Ambient → E) : Prop :=
  ∀ x ∈ F.P w s, ∃ (V : Set Ambient) (v : Ambient → E), IsOpen V ∧ x ∈ V ∧
    ContDiffOn ℝ ∞ v V ∧ EqOn v u (V ∩ F.S w)

def Test (F : Phase) (w : Sphere) (s : ℝ) (u : Ambient → E) : Prop :=
  Smooth F w s u ∧ HasCompactSupport (fun y => u (F.X w (s,y)))

variable {F : Phase} {w : Sphere} {s : ℝ}

theorem smooth_of_regular {u : Ambient → E} (hu : Regular (F.S w) u) (s : ℝ) :
    Smooth F w s u := fun x hx => hu x hx.1

theorem Smooth.pull_continuous {u : Ambient → E} (hu : Smooth F w s u)
    (hs : s ∈ Continuity.times 2) : Continuous (fun y => u (F.X w (s,y))) := by
  let X := fun y => F.X w (s,y)
  have hc : Continuous X := (F.chart w hs).1.continuous
  rw [continuous_iff_continuousAt]
  intro y
  have hx : X y ∈ F.P w s := ⟨F.mem w ⟨hs,trivial⟩,F.u_X w ⟨hs,trivial⟩⟩
  obtain ⟨V,v,ho,hV,hv,he⟩ := hu (X y) hx
  refine ((hv.continuousOn.continuousAt (ho.mem_nhds hV)).comp hc.continuousAt).congr ?_
  filter_upwards [hc.continuousAt (ho.mem_nhds hV)] with z hz
  exact he ⟨hz,F.mem w ⟨hs,trivial⟩⟩

theorem Represents.unique {u : ι → Ambient → ℝ} {z z' : Row ι ρ}
    (h : Represents F w s u z) (h' : Represents F w s u z') : z = z' :=
  funext fun i => (h i).unique (h' i)

theorem Represents.size_eq [Fintype ι] {u : ι → Ambient → ℝ} {z : Row ι ρ}
    (h : Represents F w s u z) :
    componentsH F w s ρ u = rowSize z :=
  Finset.sum_congr rfl fun i _ => (h i).size_eq

theorem rowSize_finite [Fintype ι] (z : Row ι ρ) : rowSize z < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top

theorem finite_iff [Fintype ι] {u : ι → Ambient → ℝ} :
    componentsH F w s ρ u < ⊤ ↔ ∃ z : Row ι ρ, Represents F w s u z := by
  constructor
  · intro hu
    have hh (i : ι) : Norms.leafH F w s ρ (u i) < ⊤ :=
      (Finset.single_le_sum (f := fun j => Norms.leafH F w s ρ (u j)) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans_lt hu
    choose z hz using fun i => Norms.finite_iff.mp (hh i).ne
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    rw [hz.size_eq]
    exact rowSize_finite z

end Curvature.Initial.ForcedStrip.Leaf
