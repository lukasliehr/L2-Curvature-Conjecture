import Curvature.Optical.FixedFace.Ordinary.Entries

/-!
# Sizes of the zero order fields and of the curvature

For `st:first-optical:fixed-ordinary:energy`. The size `|χ|+|d|+|κ̄|+|ζ|` collects the fields with
small ray norm and the second size adds the other fields with small fourth norm. Every entry in the
screen frame is bounded by these sizes, and the curvature entries by the five curvature sizes.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open Projection
open Strategy (entry_le_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

/-- The size `|χ|+|d|+|κ̄|+|ζ|` of the fields whose ray norm is at most h. -/
def raySize (z : Base) : ℝ :=
  (C.plane v hs).length (C.shear v) z + (C.plane v hs).length (C.energyField v 2) z +
    (C.plane v hs).length (C.energyField v 1) z + (C.plane v hs).length (C.torsion v) z

/-- The size `|χ|+|ζ|+|κ|+|κ̄|+|d|+|ν|+|k_P|` of all zero order fields. -/
def totalSize (z : Base) : ℝ :=
  (C.plane v hs).length (C.shear v) z + (C.plane v hs).length (C.torsion v) z +
    ∑ i, (C.plane v hs).length (C.energyField v i) z

theorem length_nonneg {r : ℕ} (F : Sharp.Frame.SlabField 0 r) (z : Base) :
    0 ≤ (C.plane v hs).length F z := Real.sqrt_nonneg _

theorem raySize_nonneg (z : Base) : 0 ≤ C.raySize v hs z :=
  add_nonneg (add_nonneg (add_nonneg (C.length_nonneg v hs _ z) (C.length_nonneg v hs _ z))
    (C.length_nonneg v hs _ z)) (C.length_nonneg v hs _ z)

theorem totalSize_nonneg (z : Base) : 0 ≤ C.totalSize v hs z :=
  add_nonneg (add_nonneg (C.length_nonneg v hs _ z) (C.length_nonneg v hs _ z))
    (Finset.sum_nonneg fun _ _ => C.length_nonneg v hs _ z)

theorem raySize_continuous : ContinuousOn (C.raySize v hs) (domain s) :=
  (((C.plane v hs).length_continuous (C.shear_smooth v hs)).add
    ((C.plane v hs).length_continuous (C.energyField_smooth v hs 2)) |>.add
      ((C.plane v hs).length_continuous (C.energyField_smooth v hs 1))).add
        ((C.plane v hs).length_continuous (C.torsion_smooth v hs))

theorem totalSize_continuous : ContinuousOn (C.totalSize v hs) (domain s) :=
  (((C.plane v hs).length_continuous (C.shear_smooth v hs)).add
    ((C.plane v hs).length_continuous (C.torsion_smooth v hs))).add
      (continuousOn_finsetSum _ fun i _ =>
        (C.plane v hs).length_continuous (C.energyField_smooth v hs i))

theorem size_split (z : Base) : C.totalSize v hs z = C.raySize v hs z +
    ((C.plane v hs).length (C.energyField v 0) z + (C.plane v hs).length (C.energyField v 3) z +
      (C.plane v hs).length (C.energyField v 4) z) := by
  rw [totalSize,raySize,Fin.sum_univ_five]
  ring

theorem shear_le (z : Base) : (C.plane v hs).length (C.shear v) z ≤ C.raySize v hs z := by
  rw [raySize]
  linarith only [C.length_nonneg v hs (C.energyField v 2) z,
    C.length_nonneg v hs (C.energyField v 1) z,C.length_nonneg v hs (C.torsion v) z]

theorem raySize_le (z : Base) : C.raySize v hs z ≤ C.totalSize v hs z := by
  rw [size_split]
  linarith only [C.length_nonneg v hs (C.energyField v 0) z,
    C.length_nonneg v hs (C.energyField v 3) z,C.length_nonneg v hs (C.energyField v 4) z]

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z

variable (hz : z ∈ domain s)

include hz

theorem chi_entry (i j : Fin 2) :
    |C.nullForm 𝔭 (φ i) (φ j)| ≤ (C.plane v hs).length (C.shear v) z := by
  rw [C.shear_eq]
  exact C.entry_two v hs hz (fun p => two (C.nullForm p)) i j

/-- The fields with small ray norm. -/
theorem ray_entries (i j : Fin 2) : |C.nullForm 𝔭 (φ i) (φ j)| ≤ C.raySize v hs z ∧
    |C.zeta 𝔭 (φ i)| ≤ C.raySize v hs z ∧ |C.kappaBar 𝔭 (φ i)| ≤ C.raySize v hs z ∧
      |C.deltaMinus 𝔭| ≤ C.raySize v hs z := by
  have h₁ := C.chi_entry v hs hz i j
  have h₂ : |C.zeta 𝔭 (φ i)| ≤ (C.plane v hs).length (C.torsion v) z :=
    C.entry_one v hs hz (fun p => one (C.zeta p)) i
  have h₃ : |C.kappaBar 𝔭 (φ i)| ≤ (C.plane v hs).length (C.energyField v 1) z :=
    C.entry_one v hs hz (fun p => one (C.kappaBar p)) i
  have h₄ : |C.deltaMinus 𝔭| = (C.plane v hs).length (C.energyField v 2) z :=
    (C.length_value v hs hz C.deltaMinus).symm
  have n₁ := C.length_nonneg v hs (C.shear v) z
  have n₂ := C.length_nonneg v hs (C.torsion v) z
  have n₃ := C.length_nonneg v hs (C.energyField v 1) z
  have n₄ := C.length_nonneg v hs (C.energyField v 2) z
  rw [raySize]
  exact ⟨by linarith only [h₁,n₂,n₃,n₄],by linarith only [h₂,n₁,n₃,n₄],
    by linarith only [h₃,n₁,n₂,n₄],by linarith only [h₄,n₁,n₂,n₃]⟩

/-- The remaining zero order fields. -/
theorem field_entries (i j : Fin 2) : |C.kappa 𝔭 (φ i)| ≤ C.totalSize v hs z ∧
    |acceleration B 𝔭 (φ i)| ≤ C.totalSize v hs z ∧ |C.deltaPlus 𝔭| ≤ C.totalSize v hs z ∧
      |C.incomingForm 𝔭 (φ i) (φ j)| ≤ 2 * C.totalSize v hs z := by
  have h₁ := C.ray_entries v hs hz i j
  have h₂ : |C.kappa 𝔭 (φ i)| ≤ (C.plane v hs).length (C.energyField v 0) z :=
    C.entry_one v hs hz (fun p => one (C.kappa p)) i
  have h₃ : |C.deltaPlus 𝔭| = (C.plane v hs).length (C.energyField v 3) z :=
    (C.length_value v hs hz C.deltaPlus).symm
  have h₄ : |B.product.k 𝔭 (φ i) (φ j)| ≤ (C.plane v hs).length (C.energyField v 4) z :=
    C.entry_two v hs hz (fun p => two (B.product.k p)) i j
  have n₀ := C.raySize_nonneg v hs z
  have n₂ := C.length_nonneg v hs (C.energyField v 0) z
  have n₃ := C.length_nonneg v hs (C.energyField v 3) z
  have n₄ := C.length_nonneg v hs (C.energyField v 4) z
  have ha : acceleration B 𝔭 (φ i) = C.kappa 𝔭 (φ i) - C.kappaBar 𝔭 (φ i) := by
    rw [kappaBar,sub_apply,sub_sub_cancel]
  have hb : C.incomingForm 𝔭 (φ i) (φ j) =
      -C.nullForm 𝔭 (φ i) (φ j) - 2 * B.product.k 𝔭 (φ i) (φ j) := rfl
  rw [ha,hb,size_split]
  refine ⟨by linarith only [h₂,n₀,n₃,n₄],(abs_sub _ _).trans ?_,
    by linarith only [h₃,n₀,n₂,n₄],(abs_sub _ _).trans ?_⟩
  · linarith only [h₂,h₁.2.2.1,n₃,n₄]
  · rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₄,h₁.1,n₂,n₃,n₀]

/-- The trace and the trace free part of χ. -/
theorem trace_entries (i j : Fin 2) :
    C.tau 𝔭 = ∑ l, C.nullForm 𝔭 (φ l) (φ l) ∧
    C.shearHat 𝔭 (φ i) (φ j) = C.nullForm 𝔭 (φ i) (φ j) - C.tau 𝔭 / 2 * (if i = j then 1 else 0) ∧
    |C.tau 𝔭| ≤ 2 * (C.plane v hs).length (C.shear v) z ∧
    |C.shearHat 𝔭 (φ i) (φ j)| ≤ 2 * (C.plane v hs).length (C.shear v) z := by
  have hf := screenFrame_pair C v hs hz
  have ht : C.tau 𝔭 = ∑ l, C.nullForm 𝔭 (φ l) (φ l) :=
    C.screenTrace_pair (C.faceIn_maps v hs hz) hf (C.nullForm 𝔭)
  have hh : C.shearHat 𝔭 (φ i) (φ j) =
      C.nullForm 𝔭 (φ i) (φ j) - C.tau 𝔭 / 2 * (if i = j then 1 else 0) := by
    rw [← hf.ortho i j]
    rfl
  have h (i j) := abs_le.mp (C.chi_entry v hs hz i j)
  have hτ : |C.tau 𝔭| ≤ 2 * (C.plane v hs).length (C.shear v) z := by
    rw [ht,Fin.sum_univ_two]
    exact abs_le.mpr ⟨by linarith only [h 0 0,h 1 1],by linarith only [h 0 0,h 1 1]⟩
  refine ⟨ht,hh,hτ,?_⟩
  rw [hh]
  have hτ' := abs_le.mp hτ
  split_ifs
  · exact abs_le.mpr ⟨by linarith only [h i j,hτ'],by linarith only [h i j,hτ']⟩
  · exact abs_le.mpr ⟨by linarith only [h i j,hτ'],by linarith only [h i j,hτ']⟩

omit hz in
private theorem entry_le_double (u : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    |u i j| ≤ √(∑ i, ∑ j, u i j ^ 2) := by
  refine (entry_le_norm (u i) j).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ∑ j, u i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The curvature entries of the rows. -/
theorem curvature_entries (i j : Fin 2) :
    |B.four 𝔭 (L B C.U 𝔭) (0,φ i) (L B C.U 𝔭) (0,φ j)| ≤ C.curvatureSize v hs z ∧
    |B.four 𝔭 (0,φ i) (L B C.U 𝔭) (Lbar B C.U 𝔭) (L B C.U 𝔭) / 2| ≤ C.curvatureSize v hs z ∧
    |C.rhoValue 𝔭| ≤ C.curvatureSize v hs z ∧
    |B.four 𝔭 (0,φ 0) (0,φ 1) (Lbar B C.U 𝔭) (L B C.U 𝔭)| ≤ 2 * C.curvatureSize v hs z := by
  have h (k : Fin 5) : slabSizes B 𝔭 (0,V B C.U 𝔭) (fun j => (0,φ j)) k ≤
      C.curvatureSize v hs z := by
    rw [← C.curvatureSizes_frame v hs hz]
    exact Finset.single_le_sum (fun i _ => C.curvatureSizes_nonneg v hs z i) (Finset.mem_univ k)
  refine ⟨le_trans (entry_le_double (fun i j => B.four 𝔭 (L B C.U 𝔭) (0,φ i) (L B C.U 𝔭) (0,φ j))
    i j) (h 0),?_,?_,?_⟩
  · refine le_trans (le_of_eq ?_) ((entry_le_norm (fun i => (1/2) * B.four 𝔭 (0,φ i) (L B C.U 𝔭)
      (Lbar B C.U 𝔭) (L B C.U 𝔭)) i).trans (h 1))
    rw [div_eq_inv_mul,one_div]
  · refine le_trans (le_of_eq ?_) (h 2)
    rw [rhoValue,div_eq_inv_mul,← one_div]
    rfl
  · have h₃ : |(1/2) * B.four 𝔭 (0,φ 0) (0,φ 1) (Lbar B C.U 𝔭) (L B C.U 𝔭)| ≤
        C.curvatureSize v hs z := h 3
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₃
    linarith only [h₃]

end Curvature.Optical.FixedFace.Charts
