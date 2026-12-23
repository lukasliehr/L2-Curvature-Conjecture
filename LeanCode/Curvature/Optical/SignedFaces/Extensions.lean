import Curvature.Connection.Temporal.VacuumChart
import Curvature.Geometry.SlabMetric.Space
import Curvature.Optical.ClosedData.Extensions

/-!
# Local extensions of functions on a closed product

Smooth functions on `J × ℝ³` are read on the slab of `ℝ × ℝ³`, where they extend smoothly across
the time faces. The same holds in every chart of the slices.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SlabMetric

open Angular (Space)
open Coarea (ExtendsAt)
open Optical
open Optical.ClosedData (cylinder coords)
open Optical.NormalData (Event)
open Optical.NormalizedPhase (chart_symm_smooth chart_entries)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {J : Time.Domain}

theorem points_incl (a : J) (q : J × Space) : points a (incl q) = q := ReferenceCut.label_coe _ a q

/-- A smooth scalar of the product extends smoothly near every point of the slab. -/
theorem scalar_extends {f : J × Space → ℝ} (hf : SmoothScalar A f) (a : J) {z : Event}
    (hz : z.1 ∈ J.carrier) : ExtendsAt ∞ (J.carrier ×ˢ univ) z (f ∘ points a) := by
  let q : J × Space := (⟨z.1,hz⟩,z.2)
  obtain ⟨F,U,R⟩ := hf q q (mem_extChartAt_source q)
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred q.1).open_source
  have hs (x : J × Space) : x ∈ (extChartAt A q).source ↔ x.1.val ∈ V := by
    rw [mem_source,← he]
    rfl
  refine ⟨F ∘ fwd q,fwd q ⁻¹' U ∩ Prod.fst ⁻¹' V,
    (R.isOpen.preimage (fwd_smooth q).continuous).inter (hV.preimage continuous_fst),
    ⟨?_,(hs q).mp (mem_extChartAt_source q)⟩,
    R.smooth.comp (fwd_smooth q).contDiffOn fun _ h => h.1,fun w hw => ?_⟩
  · have h := R.mem
    rwa [chart_apply (mem_extChartAt_source q)] at h
  · let x : J × Space := (⟨w.1,hw.1.1⟩,w.2)
    have hx : x ∈ (extChartAt A q).source := (hs x).mpr hw.2.2
    have hw' : points a w = x := points_mem a hw.1.1 w.2
    have hu : extChartAt A q x = fwd q w := chart_apply hx
    change F (fwd q w) = f (points a w)
    rw [hw',← hu]
    exact R.agrees x hx (hu ▸ hw.2.1)

section Chart

variable {c : ℝ} {χ : OpenPartialHomeomorph Space Space} (hχ : χ ∈ maximalAtlas S₃ ∞ Space)
    {p : Event} (hp : p.1 ∈ Icc 0 c) (hx : p.2 ∈ χ.source)

include hp in
theorem coords_mem : coords χ p ∈ cylinder 0 c Space := ⟨hp,mem_univ _⟩

include hχ hx in
theorem symm_extends : ExtendsAt ∞ (cylinder 0 c Space) (coords χ p)
    fun z : Event => (z.1,χ.symm z.2) :=
  ⟨_,Prod.snd ⁻¹' χ.target,χ.open_target.preimage continuous_snd,χ.map_source hx,
    contDiffOn_fst.prodMk ((chart_symm_smooth hχ).1.comp contDiffOn_snd fun _ h => h),
    fun _ _ => rfl⟩

include hχ hx in
theorem symm_deriv_extends : ExtendsAt ∞ (cylinder 0 c Space) (coords χ p)
    fun z : Event => fderiv ℝ χ.symm z.2 :=
  ⟨_,Prod.snd ⁻¹' χ.target,χ.open_target.preimage continuous_snd,χ.map_source hx,
    (chart_symm_smooth hχ).2.comp contDiffOn_snd fun _ h => h,fun _ _ => rfl⟩

include hχ hp hx in
/-- A field with local extensions on the slab has local extensions in the charts of the
slices. -/
theorem extends_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : Event → V}
    (hu : ExtendsAt ∞ (Icc 0 c ×ˢ univ) p u) :
    ExtendsAt ∞ (cylinder 0 c Space) (coords χ p) fun z => u (z.1,χ.symm z.2) := by
  have he : ((coords χ p).1,χ.symm (coords χ p).2) = p := Prod.ext rfl (χ.left_inv hx)
  exact ExtendsAt.comp (f := fun z : Event => (z.1,χ.symm z.2)) (T := Icc 0 c ×ˢ univ)
    (he.symm ▸ hu) (symm_extends hχ hx) (coords_mem hp) fun _ h => ⟨h.1,mem_univ _⟩

include hχ hp hx in
theorem extends_coefficients {h : Event → Chart.Form Space}
    (hh : ExtendsAt ∞ (Icc 0 c ×ˢ univ) p h) : ExtendsAt ∞ (cylinder 0 c Space) (coords χ p)
      fun z => Atlas.coefficients χ (fun x => h (z.1,x)) z.2 := by
  have hd := symm_deriv_extends (c := c) hχ hx
  have H := (extends_chart hχ hp hx hh).bilinearComp hd hd (coords_mem hp)
  convert H using 1
  funext z
  ext u v
  exact chart_entries χ (fun x => h (z.1,x)) z.2 u v

end Chart

end Curvature.SlabMetric
