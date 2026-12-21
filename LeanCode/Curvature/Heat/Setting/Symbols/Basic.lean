import Curvature.Heat.Calculus

/-!
# Compact coordinates for the half-line

For `st:heat-b:setting`, a symbol is stored in the continuous
function algebra of the resolvent interval. Evaluate it at the
finite spectral variable a by using r = 1/(1+a). The value at
the remaining endpoint is its limit at infinity.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace Curvature.Heat


abbrev Symbol := C(Y, ℝ)

namespace Symbol

def infinity : Y := ⟨0,le_rfl,zero_le_one⟩

def point (a : ℝ) : Y :=
  ⟨(1 + max 0 a)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_left _ _))⟩

theorem point_eq {a : ℝ} (ha : 0 ≤ a) : (point a : ℝ) = (1+a)⁻¹ := by
  simp [point,ha]

theorem point_pos (a : ℝ) : 0 < (point a : ℝ) :=
  inv_pos.mpr (by positivity)

theorem point_continuous : Continuous point := by
  apply Continuous.subtype_mk
  exact (continuous_const.add (continuous_const.max continuous_id)).inv₀ (fun a => (show (0:ℝ) < 1 + max 0 a by positivity).ne')

theorem point_tendsto : Tendsto point atTop (𝓝 infinity) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun a => (point a : ℝ)) atTop (𝓝 0)
  have he : Tendsto (fun a : ℝ => 1+a) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  exact (tendsto_inv_atTop_zero.comp he).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ha => (point_eq ha).symm)

def spectral (r : Y) := (r : ℝ)⁻¹ - 1

theorem pos_of_ne {r : Y} (hr : r ≠ infinity) : 0 < (r : ℝ) :=
  lt_of_le_of_ne r.property.1 (fun h => hr (Subtype.ext h.symm))

theorem spectral_nonneg {r : Y} (hr : r ≠ infinity) : 0 ≤ spectral r :=
  sub_nonneg.mpr ((one_le_inv₀ (pos_of_ne hr)).mpr r.property.2)

theorem point_spectral {r : Y} (hr : r ≠ infinity) : point (spectral r) = r := by
  apply Subtype.ext
  rw [point_eq (spectral_nonneg hr),spectral,add_sub_cancel,inv_inv]

theorem spectral_point {a : ℝ} (ha : 0 ≤ a) : spectral (point a) = a := by
  rw [spectral,point_eq ha,inv_inv,add_sub_cancel_left]

theorem spectral_tendsto : Tendsto spectral (𝓝[≠] infinity) atTop := by
  have hh : Tendsto (fun r : Y => (r : ℝ)) (𝓝[≠] infinity) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousWithinAt,
      (show ∀ᶠ y in 𝓝[≠] infinity, y ≠ infinity from self_mem_nhdsWithin).mono fun _ hr => pos_of_ne hr⟩
  exact tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp hh)

theorem spectral_continuousAt {r : Y} (hr : r ≠ infinity) : ContinuousAt spectral r :=
  (continuous_subtype_val.continuousAt.inv₀ (pos_of_ne hr).ne').sub continuousAt_const

def val (g : Symbol) (a : ℝ) := g (point a)
def limit (g : Symbol) := g infinity

theorem continuous_val (g : Symbol) : Continuous (val g) := g.continuous.comp point_continuous
theorem tendsto_val (g : Symbol) : Tendsto (val g) atTop (𝓝 (limit g)) :=
  (g.continuous.tendsto infinity).comp point_tendsto

theorem coord_val {a : ℝ} (ha : 0 ≤ a) : val coord a = (1+a)⁻¹ := point_eq ha

@[simp] theorem val_zero (a : ℝ) : val 0 a = 0 := rfl
@[simp] theorem val_one (a : ℝ) : val 1 a = 1 := rfl
@[simp] theorem val_add (g h : Symbol) (a : ℝ) : val (g+h) a = val g a + val h a := rfl
@[simp] theorem val_sub (g h : Symbol) (a : ℝ) : val (g-h) a = val g a - val h a := rfl
@[simp] theorem val_smul (t : ℝ) (g : Symbol) (a : ℝ) : val (t • g) a = t * val g a := rfl
@[simp] theorem val_mul (g h : Symbol) (a : ℝ) : val (g*h) a = val g a * val h a := rfl
@[simp] theorem val_pow (g : Symbol) (n : ℕ) (a : ℝ) : val (g ^ n) a = val g a ^ n :=
  ContinuousMap.pow_apply _ _ _

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (g : ι → Symbol) (a : ℝ) :
    val (∑ i ∈ s, g i) a = ∑ i ∈ s, val (g i) a := by
  simp only [val,ContinuousMap.sum_apply]

theorem le_iff {g h : Symbol} : g ≤ h ↔ ∀ a, 0 ≤ a → val g a ≤ val h a := by
  refine ⟨fun h a _ => h (point a),fun he r => ?_⟩
  by_cases hr : r = infinity
  · subst r
    exact le_of_tendsto_of_tendsto (tendsto_val g) (tendsto_val h)
      ((eventually_ge_atTop _).mono he)
  · simpa only [val,point_spectral hr] using! he _ (spectral_nonneg hr)

theorem val_nonneg {g : Symbol} : 0 ≤ g ↔ ∀ a, 0 ≤ a → 0 ≤ val g a := le_iff

theorem ext {g h : Symbol} (he : ∀ a, 0 ≤ a → val g a = val h a) : g = h :=
  le_antisymm (le_iff.mpr fun a ha => (he a ha).le) (le_iff.mpr fun a ha => (he a ha).ge)

theorem norm_le {g : Symbol} {C : ℝ} (hc : 0 ≤ C) :
    ‖g‖ ≤ C ↔ ∀ a, 0 ≤ a → |val g a| ≤ C := by
  rw [ContinuousMap.norm_le _ hc]
  simp only [Real.norm_eq_abs]
  refine ⟨fun h a _ => h (point a),fun h r => ?_⟩
  by_cases hr : r = infinity
  · subst r
    exact le_of_tendsto (tendsto_val g).abs ((eventually_ge_atTop _).mono h)
  · simpa only [val,point_spectral hr] using h _ (spectral_nonneg hr)

theorem norm_eq (g : Symbol) : ‖g‖ = ⨆ a : Ici (0:ℝ), |val g a| := by
  have he (a : Ici (0:ℝ)) : |val g a| ≤ ‖g‖ := (norm_le (norm_nonneg g)).mp le_rfl _ a.property
  have hb : BddAbove (range (fun a : Ici (0:ℝ) => |val g a|)) :=
    ⟨_,forall_mem_range.mpr he⟩
  have hc := (abs_nonneg _).trans (le_ciSup hb (⟨0,mem_Ici.mpr le_rfl⟩ : Ici (0:ℝ)))
  exact le_antisymm ((norm_le hc).mpr fun a ha => le_ciSup hb ⟨a,ha⟩) (ciSup_le he)

end Symbol
end Curvature.Heat
