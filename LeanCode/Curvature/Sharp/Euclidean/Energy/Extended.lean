import Curvature.Sharp.Euclidean.Energy.Value
import Curvature.Sharp.Euclidean.Tuples

/-!
# Extended energy on real lists

The value is independent of every derivative witness and
representative, with infinity assigned outside the slab domain.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice)
open Euclidean (realSize)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v w : ℝ × X → E}

namespace RealEnergy

def size (u : RealEnergy T E) : ℝ≥0∞ :=
  eLpNorm u.dt 2 (slab T) + eLpNorm u.dx 2 (slab T) + eLpNorm u.v 2 (slab T) +
    realSize (1/2) (u.value 0)

theorem value_congr {f g : RealEnergy T E} (he : f.v =ᵐ[slab T] g.v) :
    EqOn f.value g.value (Icc 0 T) :=
  f.value_unique g.value_continuous (g.value_ae.trans (Euclidean.slice_congr he.symm))

theorem size_congr {f g : RealEnergy T E} (he : f.v =ᵐ[slab T] g.v) : f.size = g.size := by
  obtain ⟨ht,hx⟩ := f.unique g he
  rw [size,size,eLpNorm_congr_ae ht,eLpNorm_congr_ae hx,eLpNorm_congr_ae he,
    value_congr he (left_mem_Icc.mpr f.pos.le)]

end RealEnergy

namespace Euclidean

def InEnergy (T : ℝ) (v : ℝ × X → E) : Prop :=
  ∃ u : RealEnergy T E, v =ᵐ[slab T] u.v

omit [FiniteDimensional ℝ E] in
theorem inEnergy_iff (hp : 0 < T) :
    InEnergy T v ↔ MemLp v 2 (slab T) ∧
      ∃ (dt : ℝ × X → E) (dx : ℝ × X → Gradient 2 E),
        MemLp dt 2 (slab T) ∧ MemLp dx 2 (slab T) ∧
        HasWeakDeriv volume (openSlab T) [(1,0)] v dt ∧
        ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] v (fun z => dx z i) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u.v_mem.ae_eq hu.symm,u.dt,u.dx,u.dt_mem,u.dx_mem,?_⟩
    rw [slab_open] at hu
    exact ⟨u.time_weak.congr hu.symm EventuallyEq.rfl,fun i =>
      (u.space_weak i).congr hu.symm EventuallyEq.rfl⟩
  · rintro ⟨hv,dt,dx,ht,hx,hdt,hdx⟩
    obtain ⟨u,he,_⟩ := RealEnergy.of_weak hp hv ht hx hdt hdx
    exact ⟨u,he⟩

open scoped Classical in
def energy (T : ℝ) (v : ℝ × X → E) : ℝ≥0∞ :=
  if h : InEnergy T v then h.choose.size else ⊤

theorem energy_of_ae {u : RealEnergy T E} (h : v =ᵐ[slab T] u.v) :
    energy T v = u.size := by
  have hh : InEnergy T v := ⟨u,h⟩
  rw [energy,dif_pos hh]
  exact RealEnergy.size_congr (hh.choose_spec.symm.trans h)

theorem energy_outside (h : ¬ InEnergy T v) : energy T v = ⊤ := dif_neg h

theorem energy_congr (he : v =ᵐ[slab T] w) : energy T v = energy T w := by
  by_cases hv : InEnergy T v
  · obtain ⟨u,hu⟩ := hv
    rw [energy_of_ae hu,energy_of_ae (he.symm.trans hu)]
  · rw [energy_outside hv,energy_outside]
    exact fun ⟨u,hu⟩ => hv ⟨u,he.trans hu⟩

end Euclidean
end Curvature.Sharp
