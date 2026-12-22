import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.EnergyProduct

/-!
# Low norms of constrained component energies

The first two estimates of `st:fd112-2:low-norms` use the actual
continuous trace of the field and the area measure of the same
time. All constants are fixed by the types and K₀.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Euclidean (energy realSize)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Family Projection Ambient Admissible Xq)
open Massive.EnergyProduct (restrict spatialNorm)
open Sobolev (L2Class Hs)
open Fourier.ProductL2 (slice)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {ι κ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype τ] {a b : ι → ℕ} {u v : κ → ℕ} {r l : τ → ℕ}

namespace Low

def capCost (K : ℝ) :=
  (1 + √K + K^(1/(4:ℝ))) * Massive.EnergySpace.traceCost

def cost (K₀ : ℝ) (a b : ι → ℕ) :=
  (2 + 2 * capCost (4*massiveCost K₀) + Massive.Arrays.bulkCost 1) *
    Massive.EnergySpace.cost (massiveCost K₀) a b

def quadraticCost (K₀ : ℝ) (a b : ι → ℕ) (u v : κ → ℕ) :=
  Massive.EnergyProduct.cost (massiveCost K₀) a b u v *
    Massive.bound (4*massiveCost K₀) u v 1 * Massive.EnergySpace.cost (massiveCost K₀) u v

theorem capCost_pos {K : ℝ} (hK : 0 < K) : 0 < capCost K :=
  mul_pos (by positivity) Massive.EnergyProduct.traceCost_pos

theorem cost_pos (h₀ : 0 < K₀) (a b : ι → ℕ) : 0 < cost K₀ a b := by
  have hh := Massive.Arrays.one_le_bulkCost (show (0:ℝ) < 1 from zero_lt_one)
  have hk := (massive_le h₀).1
  have hc := capCost_pos (by positivity : 0 < 4*massiveCost K₀)
  exact mul_pos (by positivity) (Massive.EnergySpace.cost_pos _ _ _)

end Low

namespace SmallFace

variable {A : SmallFace C p K₀ h η s} {R : A.family.Bundle a b} {S : A.family.Bundle u v}
    {T : A.family.Bundle r l} {f : PlaneEvent → Ambient a b} {g : PlaneEvent → Ambient u v}
    (d : Massive.EnergySpace.Data A.family R f)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 850000

def traceSize (t : Time s) :=
  realSize (1/2) (d.components.trace t) +
    eLpNorm (d.components.trace t) 2 (A.family.slice t).area +
    eLpNorm (d.components.trace t) 4 (A.family.slice t).area

theorem trace_bound (t : Time s) :
    traceSize d t ≤ ENNReal.ofReal (Low.capCost (4*massiveCost K₀)) * energy s f := by
  obtain ⟨U,_,_,he⟩ := d.components.half_trace A.duration C
  have h := (he _ t.property).2
  have h₁ := le_self_add.trans h
  have h₂ : eLpNorm (d.components.trace t) 2 volume ≤
      ENNReal.ofReal Massive.EnergySpace.traceCost * energy s f := by
    refine le_trans ?_ h₁
    rw [← (he _ t.property).1,← Lp.enorm_def,← ofReal_norm,Hs.realPhysical_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ _)
  have h₃ := (Sharp.Frame.leaf_two (A.family.leaf t).P _).1.trans (mul_le_mul_right h₂ _)
  have h₄ := (Sharp.Frame.leaf_norm (A.family.leaf t).P _ 4).1.trans
    (mul_le_mul_right (le_add_self.trans h) _)
  rw [ENNReal.toReal_ofNat] at h₄
  have hi : realSize (1/2) (d.components.trace t) = ‖U t‖ₑ := by
    rw [← (he _ t.property).1,Sharp.Euclidean.realSize_physical]
  unfold traceSize
  rw [hi]
  refine (add_le_add (add_le_add h₁ h₃) h₄).trans_eq ?_
  have hk := (massive_le (zero_lt_one.trans_le A.input.one)).1
  rw [Low.capCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  ring

theorem low :
    energy s f + (⨆ t : Time s, traceSize d t) + Xq C .two (restrict s f) ≤
      ENNReal.ofReal (Low.cost K₀ a b) * d.size := by
  have hi := (d.components.energy_bounds A.duration).2.trans (mul_le_mul_right d.lower _)
  have hh := iSup_le fun t => (trace_bound d t).trans (mul_le_mul_right hi _)
  have hf := (Massive.EnergyProduct.spatial_bulk C zero_lt_one d.components.mem.1
    d.components.spatial.mem d.components.spatial.ae).2.2
  have hx : eLpNorm d.components.section₁ 2 (time s) ≤ d.components.size :=
    le_trans le_self_add le_self_add
  refine (add_le_add (add_le_add hi hh) (hf.trans (mul_le_mul_right (hx.trans d.lower) _))).trans_eq ?_
  have hb := Massive.Arrays.one_le_bulkCost (show (0:ℝ) < 1 from zero_lt_one)
  have hk := (massive_le (zero_lt_one.trans_le A.input.one)).1
  have hc := Low.capCost_pos (by positivity : 0 < 4*massiveCost K₀)
  rw [Low.cost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ring

theorem quadratic (e : Massive.EnergySpace.Data A.family S g)
    (B : Ambient a b →L[ℝ] Ambient u v →L[ℝ] Ambient r l)
    (hB : Massive.EnergyProduct.Maps R S T B) :
    let w := fun z => B (f z) (g z)
    A.family.Valid T .two (restrict s w) ∧
    Xq C .two (restrict s w) ≤
      ENNReal.ofReal (Low.quadraticCost K₀ a b u v) * ‖B‖ₑ * d.size * e.size := by
  obtain ⟨_,hv,he⟩ := Massive.EnergyProduct.energy_product C B d e.components.spatial
    e.components.mem.1 e.fixed hB
  have h₁ := (Massive.EnergyProduct.area_comparison A.family S e.components.spatial e.fixed).2
  have hx : eLpNorm e.components.section₁ 2 (time s) ≤ e.components.size :=
    le_trans le_self_add le_self_add
  refine ⟨hv,(le_add_self.trans he).trans ((mul_le_mul_right
    (h₁.trans (mul_le_mul_right (hx.trans e.lower) _)) _).trans_eq ?_)⟩
  have hp := Massive.EnergyProduct.cost_pos (massiveCost K₀) a b u v
  have hn : 1 ≤ Massive.bound (4*massiveCost K₀) u v 1 := Massive.bound_ge
  rw [Low.quadraticCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp.le]
  ring

end SmallFace
end Curvature.Optical.Bootstrap
