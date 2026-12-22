import Curvature.Optical.Planar.Graph
import Curvature.Optical.Planar.Trace

/-!
# The extended energy in the parallel frame

For (N3) of `st:planar:norms`, the trace of the continuous list path
is transported back to the initial area space. The three slab terms
are determined by the weak equations. Agreement with the smooth
energy includes infinite slab or trace terms.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound basis Word components
  components_apply components_append words Spatial.array TimeConnection)
open Sharp.Frame.SlabField (vector coordinate)
open Tensor (transition transition_id transition_comp transition_inv frameMatrix)
open Heat.Plane (Comparable)

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536

def two (F : SlabField p q) := eLpNorm (A.magnitude F) 2 (slab T)

theorem two_eq (F : SlabField p q) : A.two F = eLpNorm (A.entries F) 2 (slab T) :=
  eLpNorm_norm _

theorem two_congr {F G : SlabField p q} (he : F =ᵐ[slab T] G) : A.two F = A.two G :=
  eLpNorm_congr_ae (he.mono fun z hz => by simp only [magnitude,entries,hz])

theorem mem_of_two {F : SlabField p q} (hf : Smooth T F) (h : A.two F < ⊤) :
    MemLp (A.entries F) 2 (slab T) := by
  refine ⟨?_,(A.two_eq F).symm.trans_lt h⟩
  rw [Sharp.slab_closed]
  exact (A.smooth_entries hf).continuousOn.aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

def initialLeaf := A.leaf 0 (left_mem_Icc.mpr A.time.1.le)

namespace Bulk
variable {A} {F : SlabField p q} (u : A.Bulk F)

def trace := (A.initialLeaf.read (p+q)).symm (u.value 0)

def traceSize := (A.initialLeaf.pair (p+q)).size (1/2) u.trace

def size := A.two u.dt + A.two u.dx + A.two F + u.traceSize

theorem size_unique (v : A.Bulk F) : u.size = v.size := by
  obtain ⟨ht,hx⟩ := u.unique v
  have he := u.value_congr v EventuallyEq.rfl (left_mem_Icc.mpr A.time.1.le)
  rw [size,size,A.two_congr ht,A.two_congr hx,traceSize,traceSize,trace,trace,he]

theorem traceSize_classical (hρ : A.Density) (hf : Smooth T F) :
    u.traceSize = (A.toSlab hρ).fractional (1/2) F (A.toSlab hρ).initialTime := by
  have ht := left_mem_Icc.mpr A.time.1.le
  rw [(A.toSlab hρ).fractional_eq _ _ _ (u.classical_slice hf ht),traceSize,trace,u.value_eq hf ht]
  rfl

theorem size_classical (hρ : A.Density) (hf : Smooth T F) :
    u.size = (A.toSlab hρ).energy (A.timeConnection hρ) F := by
  obtain ⟨ht,hx⟩ := u.classical hf
  rw [size,A.two_congr ht,A.two_congr hx,u.traceSize_classical hρ hf]
  rfl

end Bulk

open scoped Classical in
def energy (F : SlabField p q) : ℝ≥0∞ :=
  if h : Nonempty (A.Bulk F) then (Classical.choice h).size else ⊤

theorem energy_of_bulk {F : SlabField p q} (u : A.Bulk F) : A.energy F = u.size := by
  rw [energy,dif_pos (show Nonempty (A.Bulk F) from ⟨u⟩)]
  exact Bulk.size_unique _ _

theorem energy_outside {F : SlabField p q} (h : ¬Nonempty (A.Bulk F)) : A.energy F = ⊤ :=
  dif_neg h

theorem energy_classical (hρ : A.Density) {F : SlabField p q} (hf : Smooth T F) :
    A.energy F = (A.toSlab hρ).energy (A.timeConnection hρ) F := by
  by_cases h : Nonempty (A.Bulk F)
  · obtain ⟨u⟩ := h
    exact (A.energy_of_bulk u).trans (u.size_classical hρ hf)
  rw [A.energy_outside h]
  symm
  by_contra hn
  have hs := lt_top_iff_ne_top.mpr hn
  let Z := Sharp.Frame.spatialField (A.toSlab hρ) F
  have hi : A.two (A.Dt F) + A.two Z + A.two F +
      (A.toSlab hρ).fractional (1/2) F (A.toSlab hρ).initialTime < ⊤ := hs
  simp only [ENNReal.add_lt_top] at hi
  exact h ⟨⟨A.Dt F,Z,A.weakTime_classical hf,A.weakSpace_classical hf,
    A.mem_of_two hf hi.1.2,A.mem_of_two (A.Dt_regular hf) hi.1.1.1,
    A.mem_of_two ((A.toSlab hρ).smooth_gradient hf) hi.1.1.2⟩⟩

end Curvature.Optical.Planar.Geometry
