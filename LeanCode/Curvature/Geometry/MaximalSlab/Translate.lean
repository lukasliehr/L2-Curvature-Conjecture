import Curvature.Geometry.MaximalSlab.Rescale
import Curvature.Geometry.MaximalSlab.Flow

/-!
# Forward time and unchanged normal flow lines

Use scale one and centre at the lower end to obtain the forward clock.
The affine clock substitutions have their ordinary real derivatives,
hence the same within-derivatives at both physical ends.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

def forward : Time.Forward where
  toDomain := h.times a one_pos
  zero := by
    change 0 ∈ Icc ((a-a)/1) ((b-a)/1)
    simpa using h.lt.le
  nonneg := by
    intro u hu
    change (0:ℝ) ≤ u
    simpa using hu.1
  positive := by
    refine ⟨b-a,?_,sub_pos.mpr h.lt⟩
    change b-a ∈ Icc ((a-a)/1) ((b-a)/1)
    simpa using h.lt.le

theorem forward_carrier : h.forward.carrier = Icc 0 (b-a) := by
  change Icc ((a-a)/1) ((b-a)/1) = _
  simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem shift_apply (p : M) : scaleClock t a 1 p = t p - a := div_one _

theorem forward_index (s : J) : (h.index a one_pos s).val = s.val - a := div_one _

theorem translated :
    letI := h.scaleCharts a one_pos
    letI := h.scaleManifold a one_pos
    Temporal.Space A g h.forward.toDomain (scaleClock t a 1) := by
  letI := h.scaleCharts a one_pos
  letI := h.scaleManifold a one_pos
  have H := (h.rescale a one_pos).space
  rwa [one_pow,inv_one,one_smul] at H

include h in
theorem shift_clock (p : M) :
    mvfderiv A (scaleClock t a 1) p = mvfderiv A t p ∧
    gradient A g (scaleClock t a 1) p = gradient A g t p ∧
    lapse A g (scaleClock t a 1) p = lapse A g t p ∧
    normal A g (scaleClock t a 1) p = normal A g t p := by
  refine ⟨ContinuousLinearMap.ext fun v => (h.d_scaleClock a 1 p v).trans (div_one _),?_,?_,?_⟩
  · simpa only [one_pow,inv_one,one_smul] using h.gradient_scale a one_pos p
  · simpa only [one_pow,inv_one,one_smul] using h.lapse_scale a one_pos p
  · simpa only [one_pow,inv_one,one_smul] using h.normal_scale a one_pos p

theorem translated_cauchy (u : h.forward) :
    Causal.Cauchy A g (normal A g (scaleClock t a 1)) ((A).boundary M) (scaleClock t a 1) u.val := by
  have H := h.cauchy_scale a one_pos u
  simpa only [one_pow,inv_one,one_smul,sub_self,zero_div,sub_zero] using H

theorem hit_iff (s : J) (p : M) :
    scaleClock t a 1 p = (h.index a one_pos s).val ↔ t p = s.val := by
  rw [shift_apply,h.forward_index,sub_left_inj]

theorem shift_derivatives (s : J) :
    HasDerivWithinAt (fun x => x-a) 1 J.carrier s ∧
    HasDerivWithinAt (fun x => a+x) 1 h.forward.carrier (h.index a one_pos s).val :=
  ⟨((hasDerivAt_id' s.val).sub_const a).hasDerivWithinAt,
    ((hasDerivAt_id' _).const_add a).hasDerivWithinAt⟩

variable [T2Space M] (c : ℝ) {r : ℝ} (hr : 0 < r)

theorem path_scale (p : M) (u : h.times c hr) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).path p u.val = h.path p (c + r*u.val) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  apply (h.rescale c hr).path_unique (h.orbit_scale c hr (h.path_orbit p)) _ u.property
  change h.path p (c + r * ((t p - c)/r)) = p
  rw [show c + r*((t p-c)/r) = t p by field_simp; ring,h.path_initial]

theorem flow_scale (s u : h.times c hr) (p : Leaf (h.times c hr) (scaleClock t c r) s) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    h.relabel c hr u ((h.rescale c hr).flow s u p) =
      h.flow ((h.index c hr).symm s) ((h.index c hr).symm u) (h.relabel c hr s p) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  apply Subtype.ext
  rw [h.relabel_apply,(h.rescale c hr).flow_apply,h.flow_apply,h.relabel_apply,h.path_scale]
  rfl

end Curvature.MaximalSlab
