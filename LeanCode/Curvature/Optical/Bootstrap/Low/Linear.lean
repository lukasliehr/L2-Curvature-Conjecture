import Curvature.Optical.Massive.EnergyProduct.Components

/-!
# Constant maps and subtraction on component energies

These operations preserve all-time representatives. This applies
to the incoming second form, trace removal and the difference
of the two normal one-forms.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Low

open Sharp (X Cutoff xt time slab)
open Sharp.Euclidean (energy realSize)
open Massive.EnergySpace (components_iff post map_size)
open Sobolev (L2Class Hs HasWeakDeriv)

variable {s : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {f g : ℝ × X → V}

abbrev Datum (s : ℝ) (f : ℝ × X → V) := Massive.EnergySpace.Components s f

def sub (u : Datum s f) (w : Datum s g) : Datum s (f-g) where
  section₁ := u.section₁ - w.section₁
  derivative := u.derivative - w.derivative
  trace := u.trace - w.trace
  cap := u.cap - w.cap
  mem := u.mem.sub w.mem
  spatial := by
    refine ⟨u.spatial.mem.sub w.spatial.mem,?_⟩
    filter_upwards [u.spatial.ae,w.spatial.ae] with t ht ht'
    rw [Pi.sub_apply,map_sub]
    exact (Lp.coeFn_sub _ _).trans (ht.sub ht')
  derivative_mem := u.derivative_mem.sub w.derivative_mem
  weak := by
    have hh := HasWeakDeriv.add u.weak (HasWeakDeriv.smul w.weak (-1))
    change HasWeakDeriv volume (Sharp.openSlab s) [(1,0)] (fun x => f x - g x)
      (fun x => u.derivative x - w.derivative x)
    simpa only [sub_eq_add_neg,neg_one_smul] using hh
  value := by
    refine ⟨u.value.continuous.sub w.value.continuous,?_⟩
    filter_upwards [u.value.ae,w.value.ae] with t ht ht'
    rw [Pi.sub_apply]
    exact (Lp.coeFn_sub _ _).trans (ht.sub ht')
  initial := by rw [Pi.sub_apply,map_sub,u.initial,w.initial]

theorem sub_bound (u : Datum s f) (w : Datum s g) :
    (sub u w).size ≤ u.size + w.size := by
  refine (add_le_add (add_le_add
    (eLpNorm_sub_le u.spatial.mem.1 w.spatial.mem.1 (by norm_num : (1:ℝ≥0∞) ≤ 2))
    (eLpNorm_sub_le u.derivative_mem.1 w.derivative_mem.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)))
    (show ‖u.cap - w.cap‖ₑ ≤ ‖u.cap‖ₑ + ‖w.cap‖ₑ from enorm_sub_le)).trans_eq ?_
  unfold Massive.EnergySpace.Components.size
  ac_rfl

theorem energy_sub (hs : 0 < s) (hf : energy s f < ⊤) (hg : energy s g < ⊤) :
    energy s (f-g) ≤ 2 * (energy s f + energy s g) := by
  obtain ⟨u⟩ := (components_iff hs).mp ((Sharp.Euclidean.energy_finite_iff f).mp hf)
  obtain ⟨w⟩ := (components_iff hs).mp ((Sharp.Euclidean.energy_finite_iff g).mp hg)
  exact ((sub u w).energy_bounds hs).2.trans (mul_le_mul_right ((sub_bound u w).trans
    (add_le_add (u.energy_bounds hs).1 (w.energy_bounds hs).1)) _)

theorem energy_map (C : Cutoff) (D : V →L[ℝ] W) (hf : energy s f < ⊤) :
    energy s (D ∘ f) ≤ 20 * ENNReal.ofReal ‖D‖ * energy s f := by
  obtain ⟨u,hu⟩ := (Sharp.Euclidean.energy_finite_iff f).mp hf
  rw [Sharp.Euclidean.energy_of_ae (u := post D u) (hu.fun_comp D),
    Sharp.Euclidean.energy_of_ae hu]
  exact map_size C D u

end Curvature.Optical.Bootstrap.Low
