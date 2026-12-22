import Curvature.Optical.ClosedData.Null
import Curvature.Optical.ClosedData.Restriction
import Curvature.Optical.ClosedData.Trace
import Curvature.Optical.ClosedData.Volume

/-!
# Normal optical data on a closed slab

Definition `st:x3-098:closed-optical-data`. The open-interval datum is
recovered on the interior, local representatives determine the endpoint
jets in all directions, and the screen projector and signed fields
extend smoothly through each cap. The orientation, if specified, is
separate. No uniform collar is required.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

def acceleration (p : ℝ × M) : TangentSpace S p.2 :=
  gradient S (d.ambient.h p.1) (fun x => Real.log (d.ambient.n (p.1,x))) p.2

theorem acceleration_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) :
    differential hχ hx (d.acceleration p) = d.accelerationIn χ (coords χ p) := by
  have hi : (d.ambient.spatialIn χ (coords χ p)).IsInvertible :=
    ((d.riemannian p.1 hp.1.1).toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hx)
  apply hi.injective
  rw [accelerationIn,hi.self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := (differential hχ hx).surjective u
  have he := d.spatial_scalar hχ hp hx (f := Real.log ∘ d.ambient.n)
    (d.log_n_ext hχ hp hx) (fun _ _ h => congrArg Real.log (d.lapseIn_eq h)) v
  refine (d.spatialIn_pair hχ hx (d.acceleration p) v).trans ?_
  rw [acceleration,(d.riemannian p.1 hp.1.1).toSmoothMetric.gradient_pairing]
  exact he

theorem accelerationIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.accelerationIn χ) := by
  letI := FiniteDimensional.complete ℝ E
  have hi : (d.ambient.spatialIn χ (coords χ p)).IsInvertible :=
    ((d.riemannian p.1 hp.1.1).toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hx)
  have he := (d.spatial_ext χ hχ p hp.1 hx).inverse (mem hp.1.1) hi
  exact (he.pair ((d.log_n_ext hχ hp hx).derivative (unique d.lt))).smooth_comp
    (u := fun y => y.1 (y.2.comp (spaceL E))) (mem hp.1.1)
    (contDiff_fst.clm_apply (contDiff_snd.clm_comp contDiff_const))

theorem acceleration_interior (q : times a c × M) :
    d.interior.acceleration q = (0,d.acceleration (includeInterior q)) :=
  d.interior.acceleration_eq q

theorem screen_interior (hq : includeInterior q ∈ d.Ω) :
    d.screen (includeInterior q) (d.interior_mem hq) = d.interior.screen.fibre q := by
  have he : d.flat (includeInterior q) (d.interior_mem hq) = d.ambient.smooth.flat q := by
    apply LinearEquiv.ext
    intro x
    exact LinearMap.ext (fun y => d.metric_interior q x y)
  rw [screen,he,d.T_interior,d.V_interior hq]
  rfl

theorem tau_interior (hq : includeInterior q ∈ d.Ω) :
    d.tau (includeInterior q) (d.interior_mem hq) = d.interior.tau q := by
  rw [tau,d.screen_interior hq,d.chi_interior hq]
  exact (d.interior.screen.trace_eq d.interior.chi q).symm

theorem tauBar_interior (hq : includeInterior q ∈ d.Ω) :
    d.tauBar (includeInterior q) (d.interior_mem hq) = d.interior.tauBar q := by
  rw [tauBar,d.screen_interior hq,d.chiBar_interior hq]
  exact (d.interior.screen.trace_eq d.interior.chiBar q).symm

theorem xi_interior (hq : includeInterior q ∈ d.Ω) :
    d.xi (includeInterior q) (d.interior_mem hq) = d.interior.xi q := by
  rw [xi,d.kappa_interior hq,d.v_interior hq,d.zeta_interior hq]
  rfl

theorem zetaBar_interior (hq : includeInterior q ∈ d.Ω) :
    d.zetaBar (includeInterior q) (d.interior_mem hq) = d.interior.zetaBar q := by
  rw [zetaBar,d.kappaBar_interior hq]
  rfl

theorem delta_interior (hq : includeInterior q ∈ d.Ω) :
    d.delta (includeInterior q) = d.interior.delta q := by
  rw [delta,d.V_interior hq,d.k_interior (p := includeInterior q) q.1.property,
    d.interior.delta_eq]
  rfl

theorem q_interior (hq : includeInterior q ∈ d.Ω) : d.q (includeInterior q) = d.interior.q q := by
  have H := d.d_interior hq
  rw [defect,Pi.sub_apply,d.delta_interior hq,d.interior.d_eq] at H
  linarith only [H]

theorem nu_interior (hq : includeInterior q ∈ d.Ω) :
    d.nu (includeInterior q) = d.interior.nu q := by
  rw [nu,Pi.add_apply,d.delta_interior hq,d.q_interior hq]
  rfl

include d in
/-- Smooth representatives on different open neighbourhoods have the
same unrestricted jets, point by point on the overlap in the closed slab. -/
theorem jets_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set (ℝ × E)} {f g : ℝ × E → F} (ho : IsOpen U) (hv : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (he : EqOn f g (cylinder a c E ∩ (U ∩ V))) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (cylinder a c E ∩ (U ∩ V)) :=
  ambientJets_eqOn (unique d.lt) ho hv hf hg he m

end Curvature.Optical.ClosedData
