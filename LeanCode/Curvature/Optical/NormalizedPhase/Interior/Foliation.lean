import Curvature.Optical.BoundaryOptics.Connection
import Curvature.Optical.NormalizedPhase.SliceRiemannian

/-!
# The normal coordinate foliation of the open interior

For Lemma `st:fd119-1:slab`. On `(0,τ) × ℝ³` the lapse and the slice metrics are normal
coordinate data in the sense of `st:geometry:normal-foliation`. The slab is a neighbourhood
of an interior point, so derivatives within the slab, the connection and the second form
agree with those of the foliation.
-/

open Filter Module Set Manifold IsManifold Bundle TopologicalSpace
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase

open Angular (Space)
open NormalData (Event)
open Chart (Form Lin)
open ClosedData (times includeInterior)
open NormalFoliation (box box_atlas)
open BoundaryOptics (identity_atlas in_box box_linear box_id)

local notation "S" => 𝓘(ℝ,Space)
local notation "A" => 𝓘(ℝ,Event)
local notation "ι" => ClosedData.includeInterior
local notation "ξ" => OpenPartialHomeomorph.refl Space

namespace Product

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

include P in
theorem interior_time {t : ℝ} (ht : t ∈ Ioo 0 τ) : t ∈ I := by
  obtain h | h := P.interval <;> rw [h]
  exacts [Ioo_subset_Icc_self ht,Ioo_subset_Ico_self ht]

theorem interior_mem (p : times 0 τ × Space) : ι p ∈ P.slab :=
  ⟨P.interior_time p.1.property,mem_univ _⟩

theorem around (p : times 0 τ × Space) : P.slab ∈ 𝓝 (ι p) :=
  prod_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds p.1.property) fun _ => P.interior_time)
    univ_mem

theorem chart_smooth {χ : OpenPartialHomeomorph Space Space} (hχ : χ ∈ maximalAtlas S ∞ Space) :
    ContDiffOn ℝ ∞ (fun z : Event => Atlas.coefficients χ (fun x => P.h (z.1,x)) z.2)
      (Ioo 0 τ ×ˢ χ.target) := by
  obtain ⟨hs,h1⟩ := chart_symm_smooth hχ
  have hd : ContDiffOn ℝ ∞ (fun z : Event => fderiv ℝ χ.symm z.2) (Ioo 0 τ ×ˢ χ.target) :=
    h1.comp contDiffOn_snd fun _ hz => hz.2
  have hh : ContDiffOn ℝ ∞ (fun z : Event => P.h (z.1,χ.symm z.2)) (Ioo 0 τ ×ˢ χ.target) :=
    P.smooth_h.comp (contDiffOn_fst.prodMk (hs.comp contDiffOn_snd fun _ hz => hz.2))
      fun _ hz => ⟨P.interior_time hz.1,mem_univ _⟩
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
  exact ((hh.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
    (hd.clm_apply contDiffOn_const)).congr fun z _ => chart_entries χ (fun x => P.h (z.1,x)) z.2 u v

/-- The normal coordinate foliation of `(0,τ) × ℝ³`. -/
def data : NormalFoliation.Data (E := Space) (times 0 τ) Space where
  interval := ordConnected_Ioo
  dimension := by rw [finrank_euclideanSpace_fin]; norm_num
  n := P.n
  h t x := P.h (t,x)
  positive t ht x := P.n_pos (p := (t,x)) ⟨P.interior_time ht,mem_univ _⟩
  riemannian _ ht := P.slice_riemannian (P.interior_time ht)
  lapse χ hχ := P.smooth_n_on.comp (contDiffOn_fst.prodMk
    ((chart_symm_smooth hχ).1.comp contDiffOn_snd fun _ hz => hz.2))
      fun _ hz => ⟨P.interior_time hz.1,mem_univ _⟩
  spatial _ hχ := P.chart_smooth hχ

variable {P} {p : times 0 τ × Space}

theorem data_metric (u v : Event) : P.data.metric p u v = P.metric (ι p) u v := rfl

theorem data_T (p : times 0 τ × Space) : (P.data.T p : Event) = P.T (ι p) := by
  change ((P.n (ι p))⁻¹ • ((1:ℝ),(0:Space)) : Event) = ((P.n (ι p))⁻¹,0)
  simp

theorem data_lapse (p : times 0 τ × Space) : P.data.lapseValue p = P.n (ι p) := rfl

/-- The differential of a function on the interior is the differential within the slab. -/
theorem interior_diff {F : Event → ℝ} {f : times 0 τ × Space → ℝ}
    (hF : DifferentiableWithinAt ℝ F P.slab (ι p)) (he : f =ᶠ[𝓝 p] F ∘ ι) (v : Event) :
    mvfderiv A f p v = fderivWithin ℝ F P.slab (ι p) v := by
  have hc : f =ᶠ[𝓝 p] F ∘ box p.1 ξ := he
  have hh := act_coord (box_atlas p.1 identity_atlas) (in_box p) hc
    (hF.differentiableAt (P.around p)) (fun _ => v)
  rw [box_linear] at hh
  rw [fderivWithin_of_mem_nhds (P.around p)]
  exact hh

/-- The gradient of the foliation in the coordinates of the slab. -/
theorem interior_gradient {F : Event → ℝ} (hF : DifferentiableWithinAt ℝ F P.slab (ι p))
    {Z : Event} (hZ : ∀ X, P.metric (ι p) Z X = fderivWithin ℝ F P.slab (ι p) X) :
    gradient A P.data.metric (F ∘ ι) p = Z := by
  apply P.data.metric_injective p
  refine ContinuousLinearMap.ext fun X => ?_
  rw [P.data.smooth.gradient_pairing,interior_diff hF Filter.EventuallyEq.rfl]
  exact (hZ X).symm

theorem box_metric (t : times 0 τ) {z : Event} (hz : z ∈ (box t ξ).target) :
    Atlas.coefficients (box t ξ) P.data.metric z = P.metric z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [P.data.box_formula t identity_atlas hz,P.metric_apply,NormalFoliation.Data.spatialIn,
    BoundaryOptics.scalar_chart]
  rfl

theorem interior_christoffel (p : times 0 τ × Space) :
    Chart.christoffel (Atlas.coefficients (box p.1 ξ) P.data.metric) (ι p) = P.Γ (ι p) := by
  have hm : ι p ∈ (box p.1 ξ).target := (box p.1 ξ).map_source (in_box p)
  have he : Atlas.coefficients (box p.1 ξ) P.data.metric =ᶠ[𝓝 (ι p)] P.metric := by
    filter_upwards [(box p.1 ξ).open_target.mem_nhds hm] with z hz using box_metric p.1 hz
  rw [Γ,fderivWithin_of_mem_nhds (P.around p),← he.fderiv_eq,← box_metric p.1 hm]
  rfl

/-- The connection of the foliation is the connection of the slab. -/
theorem interior_cov {Y : TangentField Event (times 0 τ × Space)} {y : Event → Event}
    (hY : MDifferentiableAt A (A).tangent (T% Y) p) (he : ∀ q, Y q = y (ι q)) (v : Event) :
    P.data.smooth.vectorDerivative Y p v = P.cov y (ι p) v := by
  let χ := box p.1 ξ
  have hb := in_box p
  have hc := box_atlas p.1 identity_atlas
  have hh : Atlas.vectorCoords χ Y =ᶠ[𝓝 (ι p)] y := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hb)] with x hx
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hx
    rw [Atlas.vectorCoords_apply hc hq,box_id]
    exact he q
  have hv := P.data.smooth.vectorDerivative_inChart hc hb hY v
  rw [box_linear,box_linear,box_linear,he] at hv
  change _ = fderiv ℝ (Atlas.vectorCoords χ Y) (ι p) v +
    Chart.christoffel (Atlas.coefficients χ P.data.metric) (ι p) v (y (ι p)) at hv
  rw [hh.fderiv_eq,interior_christoffel] at hv
  rw [cov_apply,fderivWithin_of_mem_nhds (P.around p)]
  exact hv

/-- The second form k of the slices. -/
theorem interior_second (p : times 0 τ × Space) (u v : Space) :
    P.data.second p.1 p.2 u v = P.k (ι p) u v := by
  rw [P.data.second_apply,k_apply,
    interior_cov (P.data.T_smooth.mdifferentiable (by simp) p) data_T]
  rfl

end Product

end Curvature.Optical.NormalizedPhase
