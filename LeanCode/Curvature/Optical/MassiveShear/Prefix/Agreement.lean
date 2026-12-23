import Curvature.Optical.MassiveShear.FaceConnection

/-!
# Closed optical data with a given phase

For Theorem `st:fd115-2:massive`. The sharp prefix and the massive shear use two calculi on the
same closed slab, closed optical data with a decreasing function `U` and a normal product with an
increasing phase `u`. If the lapse, the slice metrics and `U = -u` agree on the closed slab, then
the metric, the connection, the null frame, the optical coefficients and the curvature agree at all
points of the closed slab, since both calculi differentiate within the slab.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open _root_.Curvature.Chart (Form Lin)
open ClosedData (coords)

variable {S : ℝ} {G : Geometry S} {θ : Sphere} {d : ClosedData 0 S Space Space}

/-- The closed optical data have the lapse, the slice metrics and the negative phase of the
geometry at the angle `θ`, at all points of the closed slab. -/
structure Realizes (d : ClosedData 0 S Space Space) (G : Geometry S) (θ : Sphere) : Prop where
  full : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → p ∈ d.Ω
  lapse : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → d.ambient.n p = G.slab.n p
  slices : ∀ t ∈ Icc 0 S, d.ambient.h t = G.slab.h t
  phase : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → d.U p = -G.phase.phase θ p

theorem realizes_closed (G : Geometry S) (θ : Sphere) : Realizes (G.closed θ) G θ :=
  ⟨fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

local notation "ρ₀" => chartAt Space (0 : Space)
local notation "𝓒" => ClosedData.cylinder 0 S Space

namespace Realizes

variable (H : Realizes d G θ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include H hp

theorem domain : p ∈ d.domain := ⟨⟨hp,mem_univ _⟩,H.full p hp⟩

theorem metric_eq : d.metricIn ρ₀ p = G.slab.metric p := by
  have h : d.ambient.spatialIn ρ₀ p = G.slab.h p.1 p.2 :=
    (coefficients_self (d.ambient.h p.1) 0 p.2).trans (by rw [H.slices _ hp])
  change ClosedData.productForm (d.ambient.n p) (d.ambient.spatialIn ρ₀ p) = _
  rw [h,H.lapse p hp]
  rfl

omit H hp in
theorem metricIn_slab (p : ℝ × Space) : G.slab.metricIn ρ₀ p = G.slab.metric p := by
  have h : G.slab.spatialIn ρ₀ p = G.slab.h p.1 p.2 := coefficients_self (G.slab.h p.1) 0 p.2
  change ClosedData.productForm (G.slab.n p) (G.slab.spatialIn ρ₀ p) = _
  rw [h]
  rfl

omit hp in
theorem metric_near : EqOn (d.metricIn ρ₀) (G.slab.metricIn ρ₀) 𝓒 := fun q hq =>
  (H.metric_eq hq.1).trans (metricIn_slab q).symm

theorem connection_eq : d.Γ ρ₀ p = G.conn p := by
  have hq : p ∈ 𝓒 := ⟨hp,mem_univ _⟩
  rw [ClosedData.Γ,H.metric_near hq,fderivWithin_congr H.metric_near (H.metric_near hq)]
  rfl

theorem TU_eq : d.TU p = (G.closed θ).TU p := by
  have h : EqOn (fun t => d.U (t,p.2)) (fun t => (G.closed θ).U (t,p.2)) (Icc 0 S) :=
    fun t ht => H.phase (t,p.2) ht
  rw [ClosedData.TU,ClosedData.TU,H.lapse p hp,derivWithin_congr h (h hp)]
  rfl

theorem b_eq : d.b p = G.phase.b p θ := by
  rw [ClosedData.b,H.TU_eq hp]
  exact G.phase.closed_b (mem_univ θ) G.pos rfl G.vacuum G.maximal p

theorem T_eq : d.T p = G.slab.T p := by
  rw [ClosedData.T,H.lapse p hp]
  rfl

theorem V_eq : d.V p = G.phase.N p θ := by
  have h : d.gradU p = (G.closed θ).gradU p := by
    rw [ClosedData.gradU,ClosedData.gradU,H.slices _ hp]
    exact congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (G.slab.h p.1) f p.2)
      (funext fun x => H.phase (p.1,x) hp)
  rw [ClosedData.V,H.b_eq hp,h,← G.phase.closed_b (mem_univ θ) G.pos rfl G.vacuum G.maximal p]
  exact G.phase.closed_V (mem_univ θ) G.pos rfl G.vacuum G.maximal p

theorem L_eq : d.L p = G.phase.L p θ := by
  rw [ClosedData.L,H.T_eq hp,H.V_eq hp]
  rfl

theorem B_eq : d.B p = G.phase.B p θ := by
  rw [ClosedData.B,H.T_eq hp,H.V_eq hp]
  rfl

end Realizes

end Curvature.Optical.MassiveShear.Prefix
