import Curvature.Optical.ScreenAlgebra.Fibre

/-!
# Vacuum curvature on the oriented screen

Lemma 73.5 (`st:mainresultpres:retained-null:algebra`). Only the
Ricci tensor at the point is assumed to vanish. The physical basis
has the two screen vectors in slots 1 and 2 and the spacelike
normal in slot 3. The volume hypothesis is in the order T,V,e₁,e₂.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ScreenAlgebra

open Bel (volume entries)
open Bel.Null (axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)

variable {g : BilinearField 𝓘(ℝ,E) M}
    (hg : IsLorentzian 𝓘(ℝ,E) g) {p : M}

theorem weyl_at {b : Basis Slot ℝ (TangentSpace I p)}
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0) (hv : hg.ricciJet 0 p = 0) :
    letI := tangent_finite I p
    Bel.IsWeyl (hg.flat p) (hg.curvatureTensor p) := by
  letI := tangent_finite I p
  have he : entries b (hg.curvatureTensor p) =
      fun i j k l => hg.four p (b i) (b j) (b k) (b l) := by
    funext i j k l
    rw [entries,Tensor.components_eq_evaluate,hg.curvatureTensor_apply]
    rfl
  apply Bel.isWeyl_of_entries (b := b) hb
  rw [he]
  exact Bel.vacuum_entries hg hb hv

theorem vacuum {b : Basis Slot ℝ (TangentSpace I p)}
    {o : Orientation ℝ (TangentSpace I p) Slot}
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0)
    (ho : volume (hg.flat p) o ![b 0,b 3,axis b 0,axis b 1] = 1)
    (hv : hg.ricciJet 0 p = 0) :
    letI := tangent_finite I p
    Identities (hg.flat p) o b (hg.curvatureTensor p) := by
  letI := tangent_finite I p
  exact identities (weyl_at hg hb hv) hb (orientation hb ho)

end Curvature.Optical.ScreenAlgebra
