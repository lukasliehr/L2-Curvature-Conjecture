import Curvature.WaveAtlas.Patch
import Curvature.WaveAtlas.Flow
import Curvature.WaveAtlas.Forms

/-!
# Local normal maps on the original labels

Use the full product with real time as the ambient domain.
The comparison width in `st:fd203-3:local` depends only on
the given scalar constants, even for an empty family.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local

def radius (r Λ : ℝ) := r/(16*Λ)

def speed (Λ T J : ℝ) := 2*Λ * √(Λ * Real.exp (Forms.C₂ (2*Λ) J * T))

def width (r Λ T J : ℝ) := min (T/2) (radius r Λ / (2*(speed Λ T J+1)))

theorem speed_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) (T J : ℝ) : 0 < speed Λ T J := by
  have hh := zero_lt_one.trans_le hΛ
  unfold speed
  positivity

theorem radius_pos {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) : 0 < radius r Λ :=
  div_pos hr (mul_pos (by norm_num) (zero_lt_one.trans_le hΛ))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

scoped instance (priority := low) productSpace : ChartedSpace (ℝ × X) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ X Y

scoped instance (priority := low) productManifold [IsManifold S ∞ Y] :
    IsManifold A₄ ∞ (ℝ × Y) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod S) ∞ (ℝ × Y))

def labels (c : OpenPartialHomeomorph Y X) := (chartAt ℝ (0:ℝ)).prod c

omit [ChartedSpace X Y] in
theorem labels_apply (c : OpenPartialHomeomorph Y X) (q : ℝ × Y) :
    labels c q = (q.1,c q.2) := rfl

theorem labels_mem [IsManifold S ∞ Y] {c : OpenPartialHomeomorph Y X}
    (hc : c ∈ maximalAtlas S ∞ Y) : labels c ∈ maximalAtlas A₄ ∞ (ℝ × Y) := by
  have ht := chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) (0:ℝ)
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have h := (contMDiffOn_of_mem_maximalAtlas ht).prodMap (contMDiffOn_of_mem_maximalAtlas hc)
    rw [modelWithCornersSelf_prod]
    erw [← chartedSpaceSelf_prod]
    exact h
  · have h := (contMDiffOn_symm_of_mem_maximalAtlas ht).prodMap
      (contMDiffOn_symm_of_mem_maximalAtlas hc)
    rw [modelWithCornersSelf_prod]
    erw [← chartedSpaceSelf_prod]
    exact h

end Local

namespace PatchFamily
open scoped Curvature.WaveAtlas.Local
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

include Q in
theorem width_bounds : Local.width r Λ T J ∈ Ioo (0:ℝ) T := by
  have hs := Local.speed_pos P.lower T J
  have hr := Local.radius_pos L.r_mem.1 P.lower
  exact ⟨lt_min (half_pos Q.time.1) (div_pos hr (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self Q.time.1)⟩

def local_map (α : A) (i : L.Patches) (q : ℝ × Y) :=
  (Q.patch α i).Z (q.1,L.θ i q.2)

theorem local_map_smooth (α : A) (i : L.Patches) :
    ContMDiffOn A₄ D₄ ∞ (Q.local_map α i) (Ioo (-T) T ×ˢ (L.θ i).source) :=
  (contMDiffOn_iff_contDiffOn.mpr (Q.patch α i).Z_smooth).comp
    ((contMDiffOn_of_mem_maximalAtlas (Local.labels_mem (L.θ_atlas i))).mono
      (fun _ hx => ⟨trivial,hx.2⟩)) fun _ hx => ⟨hx.1,trivial⟩

end PatchFamily
end Curvature.WaveAtlas
