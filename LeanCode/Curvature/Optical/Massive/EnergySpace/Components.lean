import Curvature.Optical.Massive.EnergySpace.Graph
import Curvature.Optical.Massive.EnergySpace.Map
import Curvature.Optical.Massive.EnergySpace.Trace

/-!
# Component characterization and trace

For `st:fm110-2:energy-space`, the ambient real component space
includes the two copies of every complex summand. Any constant
projection is allowed. The weak derivative and cap values are
identified before any estimate is transferred.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy Cutoff)
open Sharp.Euclidean (InEnergy energy realSize)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v : ℝ × X → V}

structure Components (s : ℝ) (v : ℝ × X → V) where
  section₁ : ℝ → Hs.realSpace 1 2 V
  derivative : ℝ × X → V
  trace : ℝ → L2Class 2 V
  cap : Hs.realSpace (1/2) 2 V
  mem : MemLp v 2 (slab s)
  spatial : Spatial s v section₁
  derivative_mem : MemLp derivative 2 (slab s)
  weak : Hodge.WeakTime s v derivative
  value : Hodge.TimeValue s v trace
  initial : Hs.realPhysical (by norm_num) cap = trace 0

def Components.size (d : Components s v) :=
  eLpNorm d.section₁ 2 (time s) + eLpNorm d.derivative 2 (slab s) + ‖d.cap‖ₑ

def components (u : RealEnergy s V) (he : u.v =ᵐ[slab s] v) : Components s v where
  section₁ := u.space
  derivative := u.dt
  trace := u.value
  cap := u.initial
  mem := u.v_mem.ae_eq he
  spatial := by
    refine ⟨u.space_mem,?_⟩
    filter_upwards [u.space_value,((timeValue u).congr he).ae] with t ht hh
    rw [ht]
    exact hh
  derivative_mem := u.dt_mem
  weak := u.time_weak.congr (by rw [← Sharp.slab_open]; exact he) EventuallyEq.rfl
  value := (timeValue u).congr he
  initial := u.initial_eq

theorem components_iff (hs : 0 < s) : InEnergy s v ↔ Nonempty (Components s v) := by
  constructor
  · rintro ⟨u,he⟩
    exact ⟨components u he.symm⟩
  rintro ⟨d⟩
  obtain ⟨g,hg,hw⟩ := (spatial_iff d.mem).mp ⟨d.section₁,d.spatial⟩
  exact (Sharp.Euclidean.inEnergy_iff hs).mpr
    ⟨d.mem,d.derivative,g,d.derivative_mem,hg,d.weak,hw⟩

namespace Components

variable (d : Components s v) {u : RealEnergy s V} (he : u.v =ᵐ[slab s] v)

include he

theorem agrees : u.dt =ᵐ[slab s] d.derivative ∧ EqOn u.value d.trace (Icc 0 s) ∧
    u.initial = d.cap ∧ u.space =ᵐ[time s] d.section₁ := by
  have ht := ((timeValue u).congr he).unique d.value u.pos
  refine ⟨?_,ht,?_,?_⟩
  · rw [Sharp.slab_open] at he ⊢
    exact (u.time_weak.congr he EventuallyEq.rfl).unique d.weak
  · apply Hs.realPhysical_injective (by norm_num : (0:ℝ) ≤ 1/2)
    rw [u.initial_eq,d.initial,ht (left_mem_Icc.mpr u.pos.le)]
  filter_upwards [(components u he).spatial.eq_ae d.mem,d.spatial.eq_ae d.mem] with t h₁ h₂
  exact Hs.realPhysical_injective zero_le_one (h₁.trans h₂.symm)

theorem size_eq : d.size =
    eLpNorm u.space 2 (time s) + eLpNorm u.dt 2 (slab s) + ‖u.initial‖ₑ := by
  obtain ⟨ht,_,hc,hx⟩ := d.agrees he
  rw [size,eLpNorm_congr_ae ht,eLpNorm_congr_ae hx,hc]

omit he in
private theorem bounds {a b c : ℝ≥0∞} (h : a^2 = b^2 + c^2) :
    a ≤ c + b ∧ c + b ≤ 2 * a := by
  have hsq (r w : ℝ≥0∞) : r^2 ≤ w^2 ↔ r ≤ w := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_two]
    exact (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le
  constructor
  · rw [← hsq,h,add_sq,add_comm (b^2)]
    exact add_le_add le_self_add le_rfl
  rw [two_mul]
  exact add_le_add ((hsq _ _).mp (le_add_self.trans_eq h.symm))
    ((hsq _ _).mp (le_self_add.trans_eq h.symm))

theorem equivalent : d.size ≤ u.size ∧ u.size ≤ 2 * d.size := by
  rw [d.size_eq he,u.size_eq]
  have hb := bounds (space_sq u)
  rw [add_assoc (eLpNorm u.dt _ _) (eLpNorm u.dx _ _),
    add_comm (eLpNorm u.dt _ _),mul_add,mul_add]
  exact ⟨add_le_add (add_le_add hb.1 le_rfl) le_rfl,add_le_add (add_le_add hb.2
    (le_mul_of_one_le_left zero_le (by norm_num))) (le_mul_of_one_le_left zero_le (by norm_num))⟩

omit he in
theorem energy_bounds (hs : 0 < s) : d.size ≤ energy s v ∧ energy s v ≤ 2 * d.size := by
  obtain ⟨u,hu⟩ := (components_iff hs).mpr ⟨d⟩
  rw [Sharp.Euclidean.energy_of_ae hu]
  exact d.equivalent hu.symm

omit he in
theorem constraints (hs : 0 < s) (P : V →L[ℝ] V) (hp : P ∘ v =ᵐ[slab s] v) :
    P ∘ d.derivative =ᵐ[slab s] d.derivative ∧
      ∀ t ∈ Icc 0 s, ∀ᵐ x ∂volume, P (d.trace t x) = d.trace t x := by
  obtain ⟨u,hu⟩ := (components_iff hs).mpr ⟨d⟩
  have hpu := (hu.symm.fun_comp P).trans (hp.trans hu)
  obtain ⟨ht,hv,_⟩ := d.agrees hu.symm
  refine ⟨(ht.symm.fun_comp P).trans ((derivatives_fixed u P hpu).1.trans ht),?_⟩
  intro t hh
  rw [← hv hh]
  exact value_fixed u P hpu hh

omit he in
theorem half_trace (hs : 0 < s) (C : Cutoff) :
    ∃ U : ℝ → Hs.realSpace (1/2) 2 V, ContinuousOn U (Icc 0 s) ∧ U 0 = d.cap ∧
      ∀ t ∈ Icc 0 s, Hs.realPhysical (by norm_num) (U t) = d.trace t ∧
        ‖U t‖ₑ + eLpNorm (d.trace t) 4 volume ≤ ENNReal.ofReal traceCost * energy s v := by
  obtain ⟨u,hu⟩ := (components_iff hs).mpr ⟨d⟩
  obtain ⟨_,hv,hc,_⟩ := d.agrees hu.symm
  refine ⟨path C u,path_continuous C u,(path_initial C u).trans hc,fun t ht => ?_⟩
  rw [← hv ht,Sharp.Euclidean.energy_of_ae hu]
  have hh := trace_bound C u ht
  have ha := path_physical C u ht
  have heq : realSize (1/2) (u.value t) = ‖path C u t‖ₑ := by
    rw [← ha,Sharp.Euclidean.realSize_physical]
  rw [heq] at hh
  exact ⟨ha,hh⟩

end Components

end Curvature.Optical.Massive.EnergySpace
