import Curvature.Exterior.Rescale.Metric

/-!
# Vacuum and second form on the rescaled normal slab

Lemma 70.5 (`st:fd094-1:rescale`). On the rescaled slab the lapse and
the spatial metric are composed with the placement. In the second
form, the derivative in time also contributes the length scale.
-/

open Set
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Rescale

open Einstein (X SpatialVector Sym point)
open Einstein.BottomConstraints (Data domain induced)
open Sobolev (axis)

variable {R S : ℝ} {n : X → ℝ} {g : X → Sym 3} {z : X}

/-- Local extensions and the interior vacuum equation hold on the
rescaled cylinder. -/
theorem data (hR : 0 < R) (c : SpatialVector) (d : Data S univ n g) :
    Data (S / lengthScale R) univ (n ∘ placement R c) (g ∘ placement R c) := by
  have hm := maps_domain S hR c
  refine ⟨div_pos d.duration (scale_pos hR),isOpen_univ,fun _ => germ hR c d.lapse,
    fun _ => germ hR c d.spatial,fun _ hz => d.positive _ (hm hz),
    fun _ hz => d.definite _ (hm hz),?_⟩
  intro w hw
  rw [ambient_comp,ricci,d.vacuum _ (maps_inside S hR c hw),smul_zero]

/-- One factor of the length scale remains at either time face. -/
theorem second (hR : 0 < R) (c : SpatialVector) (d : Data S univ n g)
    (hz : z ∈ domain (S / lengthScale R) univ) :
    Einstein.BottomConstraints.second (domain (S / lengthScale R) univ)
        (n ∘ placement R c) (g ∘ placement R c) z =
      lengthScale R • Einstein.BottomConstraints.second (domain S univ) n g (placement R c z) := by
  unfold Einstein.BottomConstraints.second
  rw [derivativeWithin g d.duration hR c hz]
  exact smul_comm _ (lengthScale R)
    (fderivWithin ℝ g (domain S univ) (placement R c z) (axis 0)).val

theorem induced_placement (g : X → Sym 3) (R : ℝ) (c x : SpatialVector) :
    induced (g ∘ placement R c) x = induced g (c + lengthScale R • x) := by
  simp only [induced,Function.comp_apply,placement_point,mul_zero]

theorem initial (hR : 0 < R) (c : SpatialVector) (d : Data S univ n g) (x : SpatialVector) :
    Einstein.BottomConstraints.initial (domain (S / lengthScale R) univ)
        (n ∘ placement R c) (g ∘ placement R c) x =
      lengthScale R • Einstein.BottomConstraints.initial (domain S univ) n g
        (c + lengthScale R • x) := by
  have hx : point 0 x ∈ domain (S / lengthScale R) univ :=
    (data hR c d).bottom (mem_univ x)
  unfold Einstein.BottomConstraints.initial
  rw [second hR c d hx,placement_point,mul_zero]

end Curvature.Exterior.Rescale
