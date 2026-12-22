import Curvature.Exterior.Column.Match.Physical
import Curvature.Exterior.Column.Reflected
import Curvature.Exterior.Column.Scaled

/-!
# Matching the twice rescaled physical column

For `st:fd094-1:comparison` the rescaled physical second form and the
velocity data of the reflected model both contain one power of ρ.
The matching theorem accounts for the two orientation changes.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym)
open Einstein.BottomConstraints (NormalExtension)
open ModelScales (column)
open RicciCoordinates (form)

attribute [local instance] charts leafManifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {P : Parameters} {η τ δ : ℝ} {M : ℕ → ℝ} {f : Fields} {j : ℕ}
    {c p : SpatialVector} {G : X → Sym 4} {V : Set X}

local notation "F" => f.scaled (radius j) c
local notation "ρ" => column δ (radius j)
local notation "Δ" => Scaled.fields f j c ρ p

theorem scaled_match (d : Input P η f) (dev : Einstein.FixedCylinder.Development τ (f.amplitude j) M
      ((F).spatial 0) ((F).k 0) V G)
    (e : ModelData.Matching τ (f.amplitude j) M ((F).spatial 0) ((F).k 0) G)
    (hc : ∀ q, 0 < M q)
    (hb : ModelScales.Bounds P.K δ (M 0) (M 1) τ (radius j) η f.S (f.amplitude j))
    (hδ : δ ≤ Registration.SmallGraph.delta 1 (1/100) 1 1)
    (hp : p ∈ ball (0:SpatialVector) (1/2))
    (A : NormalExtension (Δ).S univ (Δ).n (Δ).g) (ha : A.V = univ) :
    let a := Scaled.data d j c hb.column_mem.1 p
    let C := cut A ha a
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts a
    letI := cutLeafManifold a
    Nonempty (Reversed.Match (physical A ha a P.ellipticity (Scaled.lapse d j c hb.column_mem.1 p)
      (Scaled.lower d j c hb.column_mem.1 p)) (Reflected.model ρ p G)) := by
  intro a C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts a
  letI := cutLeafManifold a
  have ht : (Δ).S ≤ Registration.SmallGraph.delta 1 (1/100) 1 1 := by
    rw [Scaled.duration]
    exact hb.width.2.trans hδ
  obtain ⟨H,hbase⟩ := Reflected.matched dev e hc hb hp
  have hl := Scaled.lapse d j c hb.column_mem.1 p
  have hm := Scaled.lower d j c hb.column_mem.1 p
  have hacc := Scaled.acceleration_global d j c hb.column_mem.1 p hb.acceleration A ha
  refine match_of_data (f := Δ) A ha a P.ellipticity hl hm hacc ht H ?_
  simp_rw [Scaled.spatial_zero, Scaled.second_zero d j c hb.column_mem.1 p]
  exact hbase

end Curvature.Exterior.Column
