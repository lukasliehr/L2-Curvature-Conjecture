import Curvature.Optical.Planar.Components.Slab
import Curvature.Optical.Planar.Energy

/-!
# Component energies

`st:planar:components`. The component list of a field with finite planar
energy in the parallel frame has a finite Euclidean energy with the
same time derivative and the same time representative. The constant is one
plus the costs of the first-order and half-order scalarization estimates.
It is chosen from `K` and the tensor type before the slab and the field.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X slab RealEnergy)
open Sharp.Frame
open Sharp.Euclidean (realSize)

variable {K T : ℝ} {p q : ℕ}

/-- The constant of `st:planar:components`. -/
def componentCost (K : ℝ) (p q : ℕ) : ℝ := 1 + firstCost K (p+q) + frameFactor K (p+q) (1/2)

theorem componentCost_pos (hK : 0 < K) (p q : ℕ) : 0 < componentCost K p q := by
  have h₁ := firstCost_pos hK (p+q)
  have h₂ := frameFactor_pos hK (p+q) (s := 1/2) ⟨by norm_num,by norm_num⟩
  unfold componentCost
  positivity

private theorem combine (a b c d x y : ℝ≥0∞) :
    a + x * (b + c) + c + y * d ≤ (1 + x + y) * (a + b + c + d) := by
  have h₁ : a + c ≤ a + b + c + d := by
    rw [add_right_comm a b c]
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  have h₂ : b + c ≤ a + b + c + d := by
    rw [add_assoc a b c]
    exact (le_add_left le_rfl).trans (le_add_right le_rfl)
  have h₃ : d ≤ a + b + c + d := le_add_left le_rfl
  calc a + x * (b + c) + c + y * d = (a + c) + x * (b + c) + y * d := by ring
    _ ≤ (a + b + c + d) + x * (a + b + c + d) + y * (a + b + c + d) := by gcongr
    _ = (1 + x + y) * (a + b + c + d) := by ring

namespace Geometry

variable {A : Geometry K T} {F : SlabField p q}

/-- The initial term, with the trace expressed in the parallel frame. -/
theorem Bulk.initial_bound (u : A.Bulk F) :
    realSize (1/2) (u.value 0) ≤ ENNReal.ofReal (frameFactor K (p+q) (1/2)) * u.traceSize := by
  have h := (Scalarization.fractional A.initialLeaf (s := 1/2) ⟨by norm_num,by norm_num⟩
    u.trace (u.value 0)).1
  have he : A.initialLeaf.read (p+q) u.trace = u.value 0 := LinearEquiv.apply_symm_apply _ _
  rwa [he] at h

/-- The Euclidean energy record of the component list. -/
theorem Bulk.components (u : A.Bulk F) : ∃ w : RealEnergy T (ListSpace (p+q)),
    A.entries F =ᵐ[slab T] w.v ∧ A.entries u.dt =ᵐ[slab T] w.dt ∧
    A.componentRows F u.dx =ᵐ[slab T] w.dx ∧ EqOn w.value u.value (Icc 0 T) ∧
    w.size ≤ ENNReal.ofReal (componentCost K p q) * u.size := by
  obtain ⟨w,hv,ht,hx⟩ := RealEnergy.of_weak A.time.1 u.value_mem u.time_mem u.rows_mem
    u.weak_entries u.weak_rows
  have he : EqOn w.value u.value (Icc 0 T) :=
    w.value_unique u.value_continuous (u.value_ae.trans (Sharp.Euclidean.slice_congr hv))
  refine ⟨w,hv,ht,hx,he,?_⟩
  have hK := (A.P 0).pos
  have hf := frameFactor_pos hK (p+q) (s := 1/2) ⟨by norm_num,by norm_num⟩
  have hc : ENNReal.ofReal (componentCost K p q) = 1 + ENNReal.ofReal (firstCost K (p+q)) +
      ENNReal.ofReal (frameFactor K (p+q) (1/2)) := by
    rw [componentCost,ENNReal.ofReal_add (add_nonneg zero_le_one (firstCost_pos hK _).le) hf.le,
      ENNReal.ofReal_add zero_le_one (firstCost_pos hK _).le,ENNReal.ofReal_one]
  rw [hc,RealEnergy.size,Bulk.size,he (left_mem_Icc.mpr A.time.1.le),← eLpNorm_congr_ae hv,
    ← eLpNorm_congr_ae ht,← eLpNorm_congr_ae hx,A.two_eq,A.two_eq,A.two_eq]
  exact (add_le_add (add_le_add (add_le_add le_rfl u.rows_bound) le_rfl) u.initial_bound).trans
    (combine _ _ _ _ _ _)

/-- The estimate with the explicit constant. It is trivial when the energy is infinite. -/
theorem component_energy (A : Geometry K T) (F : SlabField p q) :
    Sharp.Euclidean.energy T (A.entries F) ≤
      ENNReal.ofReal (componentCost K p q) * A.energy F := by
  by_cases h : Nonempty (A.Bulk F)
  · obtain ⟨u⟩ := h
    obtain ⟨w,hv,_,_,_,hw⟩ := u.components
    rw [A.energy_of_bulk u,Sharp.Euclidean.energy_of_ae hv]
    exact hw
  · rw [A.energy_outside h,ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (componentCost_pos (A.P 0).pos p q)).ne']
    exact le_top

/-- The component list of a field of finite energy lies in the Euclidean energy class. -/
theorem components_inEnergy (A : Geometry K T) {F : SlabField p q} (h : A.energy F < ⊤) :
    Sharp.Euclidean.InEnergy T (A.entries F) :=
  (Sharp.Euclidean.energy_finite_iff _).mp ((A.component_energy F).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h))

end Geometry

/-- `st:planar:components`. The constant depends on `K` and the tensor type only. -/
theorem component_energies (hK : 1 ≤ K) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (A : Geometry K T) (F : SlabField p q), A.energy F < ⊤ →
      Sharp.Euclidean.energy T (A.entries F) ≤ ENNReal.ofReal C * A.energy F :=
  ⟨componentCost K p q,componentCost_pos (zero_lt_one.trans_le hK) p q,
    fun _ A F _ => A.component_energy F⟩

end Curvature.Optical.Planar
