import Curvature.Sharp.Euclidean.Energy.Space
import Curvature.Sharp.Setting.Slices

/-!
# The real trace at time zero

The half-order initial value is a real Sobolev class. Its size
is included in the extended energy on slab representatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs Complexified Gradient embedL2)
open Euclidean (realSize)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace RealEnergy

variable (u : RealEnergy T E)

def initial : Hs.realSpace (1/2) 2 E :=
  ⟨u.complex.initial,real_of_physical (by norm_num)
    (u.complex.initial_eq.trans (u.embed_value (left_mem_Icc.mpr u.pos.le)).symm)⟩

theorem initial_eq : Hs.realPhysical (by norm_num) u.initial = u.value 0 := by
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,u.embed_value (left_mem_Icc.mpr u.pos.le)]
  exact u.complex.initial_eq

theorem initial_size : realSize (1/2) (u.value 0) = ‖u.initial‖ₑ := by
  rw [← u.initial_eq,Euclidean.realSize_physical]

theorem size_eq : u.size =
    eLpNorm u.dt 2 (slab T) + eLpNorm u.dx 2 (slab T) + eLpNorm u.v 2 (slab T) +
      ‖u.initial‖ₑ := by rw [size,u.initial_size]

theorem size_complex : u.size = ENNReal.ofReal u.complex.E := by
  have he : eLpNorm u.complex.dt 2 (slab T) = eLpNorm u.dt 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall fun x => Complexified.embed.norm_map (u.dt x))
  have hf : eLpNorm u.complex.v 2 (slab T) = eLpNorm u.v 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall fun x => Complexified.embed.norm_map (u.v x))
  have hg : eLpNorm u.complex.dx 2 (slab T) = eLpNorm u.dx 2 (slab T) :=
    eLpNorm_congr_norm_ae (.of_forall fun x => Sobolev.norm_embedGradient (u.dx x))
  rw [u.size_eq,u.complex.E_enorm,he,hf,hg]
  rfl

theorem size_finite : u.size < ⊤ := u.size_complex.trans_lt ENNReal.ofReal_lt_top

theorem multiplier_eq : Euclidean.M T u.v = eLpNorm u.dx 2 (slab T) + Q T u.v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Euclidean.M_eq u.sliceGradient

end RealEnergy

theorem Euclidean.energy_finite_iff (v : ℝ × X → E) :
    Euclidean.energy T v < ⊤ ↔ Euclidean.InEnergy T v := by
  by_cases hv : Euclidean.InEnergy T v
  · obtain ⟨u,hu⟩ := hv
    exact iff_of_true ((Euclidean.energy_of_ae hu).trans_lt u.size_finite) ⟨u,hu⟩
  · simp [hv,Euclidean.energy_outside hv]

end Curvature.Sharp
