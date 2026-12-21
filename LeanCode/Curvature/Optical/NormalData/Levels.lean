import Curvature.Optical.NormalData.Phase

/-!
# Product boundary and transversality for a slab level

The convention of `st:fd031-1:normal-data` uses local smooth
ambient charts on both sides of any included cap. They take the
time strip to the time strip and the hypersurface to a constant
scalar coordinate. Its tangent is therefore the full kernel
of the differential of that coordinate, even at a cap.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

def level (I : Set ℝ) (u : Family) (w : Sphere) (s : ℝ) : Set Event :=
  {z | z.1 ∈ I ∧ u (z.1,z.2,w) = s}

def sliceTangent : Submodule ℝ Event :=
  LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ Space).toLinearMap

structure LevelChart (I : Set ℝ) (u : Family) (w : Sphere) (s : ℝ) (z : Event) where
  chart : OpenPartialHomeomorph Event (ℝ × PhaseSpace w)
  mem : z ∈ chart.source
  smooth : ContDiffOn ℝ ∞ chart chart.source
  inverse : ContDiffOn ℝ ∞ chart.symm chart.target
  slab : ∀ p ∈ chart.source, p.1 ∈ I ↔ (chart p).1 ∈ I
  flat : ∀ p ∈ chart.source, p.1 ∈ I →
    (p ∈ level I u w s ↔ (chart p).2.fst = s)

namespace LevelChart
variable {I : Set ℝ} {u : Family} {w : Sphere} {s : ℝ} {z : Event}
    (e : LevelChart I u w s z)

def coordinate (p : Event) := (e.chart p).2.fst

def tangent : Submodule ℝ Event := LinearMap.ker (fderiv ℝ e.coordinate z).toLinearMap

def Transverse : Prop := e.tangent ⊔ sliceTangent = ⊤

theorem product (p : Event) (hp : p ∈ e.chart.source) :
    p ∈ level I u w s ↔ (e.chart p).1 ∈ I ∧ (e.chart p).2.fst = s := by
  constructor
  · intro hm
    exact ⟨(e.slab _ hp).mp hm.1,(e.flat _ hp hm.1).mp hm⟩
  · rintro ⟨ht,hs⟩
    exact (e.flat _ hp ((e.slab _ hp).mpr ht)).mpr hs

theorem transverse_of_spatial {v : Space} (hv : fderiv ℝ e.coordinate z (0,v) ≠ 0) :
    e.Transverse := by
  let L := fderiv ℝ e.coordinate z
  apply top_unique
  intro p _
  let q := (L p / L (0,v)) • ((0:ℝ),v)
  refine Submodule.mem_sup.mpr ⟨p-q,?_,q,?_,sub_add_cancel _ _⟩
  · change L (p-q) = 0
    rw [map_sub]
    unfold q
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (show L (0,v) ≠ 0 from hv),sub_self]
  · change q.1 = 0
    simp [q]

end LevelChart

def EmbeddedLevel (I : Set ℝ) (u : Family) (w : Sphere) (s : ℝ) : Prop :=
  ∀ z ∈ level I u w s, Nonempty (LevelChart I u w s z)

def TransverseLevel (I : Set ℝ) (u : Family) (w : Sphere) (s : ℝ) : Prop :=
  ∀ z ∈ level I u w s, ∃ e : LevelChart I u w s z, e.Transverse

theorem TransverseLevel.embedded {I : Set ℝ} {u : Family} {w : Sphere} {s : ℝ}
    (h : TransverseLevel I u w s) : EmbeddedLevel I u w s :=
  fun z hz => ⟨(h z hz).choose⟩

end Curvature.Optical.NormalData
