import Curvature.Exterior.Column.Match.Scaled
import Curvature.Exterior.Column.Cartesian

/-!
# The reflected comparison map on one unit column

For Step 2 of `st:fd094-1:comparison`, choose a single ambient
extension. The cap data, acceleration estimate and Cartesian transfer
all use that extension and the same cut of the physical column.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym)
open ModelScales (column)

attribute [local instance] charts leafManifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {P : Parameters} {η τ δ : ℝ} {M : ℕ → ℝ} {f : Fields} {j : ℕ}
    {c p : SpatialVector} {G : X → Sym 4} {V : Set X}

local notation "F" => f.scaled (radius j) c
local notation "ρ" => column δ (radius j)
local notation "Δ" => Scaled.fields f j c ρ p

theorem unit_map (d : Input P η f) (dev : Einstein.FixedCylinder.Development τ (f.amplitude j) M
      ((F).spatial 0) ((F).k 0) V G)
    (e : ModelData.Matching τ (f.amplitude j) M ((F).spatial 0) ((F).k 0) G)
    (hc : ∀ q, 0 < M q)
    (hb : ModelScales.Bounds P.K δ (M 0) (M 1) τ (radius j) η f.S (f.amplitude j))
    (hδ : δ ≤ Registration.SmallGraph.delta 1 (1/100) 1 1)
    (hp : p ∈ ball (0:SpatialVector) (1/2)) :
    ∃ Y : X → X, UnitMap Δ (Reflected.model ρ p G) Y := by
  let a := Scaled.data d j c hb.column_mem.1 p
  obtain ⟨A,ha⟩ := extension a
  let C := cut A ha a
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts a
  letI := cutLeafManifold a
  obtain ⟨m⟩ := scaled_match d dev e hc hb hδ hp A ha
  exact cartesian (f := Δ) A ha a P.ellipticity (Scaled.lapse d j c hb.column_mem.1 p)
    (Scaled.lower d j c hb.column_mem.1 p) m

end Curvature.Exterior.Column
