import Curvature.Connection.Temporal.SlabFrame
import Curvature.Coulomb.Data.Family
import Curvature.Optical.NormalizedPhase.Interior.Foliation

/-!
# Vacuum normal charts

Definition `st:fd038-2:normal`. The coefficients n and g are smooth on the closed slab
`[0,a] × ℝ³`, with `0 < n ≤ 1` and g positive definite. The metric `-n² dt² + g` is Ricci flat and
its slices are maximal. The interior is a normal coordinate foliation with the same second form. A
smooth orthonormal frame of the slices gives an adapted-frame setting on the closed slab, and a
Coulomb frame gives a normal product.
-/

open Filter Module Set Manifold IsManifold Bundle TopologicalSpace
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Chart (Form Lin)
open Bel (ChartSmooth)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase (riemannian_of_smooth chart_symm_smooth chart_entries)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open ClosedData (times includeInterior)
open NormalFoliation (box box_atlas)
open BoundaryOptics (identity_atlas in_box box_id)

local notation "S" => 𝓘(ℝ,X)
local notation "A₀" => 𝓘(ℝ,Event)
local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "ι" => ClosedData.includeInterior
local notation "ξ" => OpenPartialHomeomorph.refl X

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Foliation

variable {J : Time.Domain} (P : SlabMetric J) {c : ℝ} (hc : Ioo 0 c ⊆ J.carrier)

/-- The normal coordinate foliation of the open product `(0,c) × ℝ³` in a slab. -/
def slabFoliation : NormalFoliation.Data (E := X) (times 0 c) X where
  interval := ordConnected_Ioo
  dimension := by rw [finrank_euclideanSpace_fin]; norm_num
  n := P.n
  h t x := P.h (t,x)
  positive t ht x := P.n_pos (p := (t,x)) ⟨hc ht,mem_univ _⟩
  riemannian t ht := riemannian_of_smooth
    (leaf_smooth (slab_chart.mp P.smooth_h) fun x => ⟨hc ht,mem_univ x⟩)
    (fun x => P.h_symm (p := (t,x)) ⟨hc ht,mem_univ x⟩)
    fun x => P.h_pos (p := (t,x)) ⟨hc ht,mem_univ x⟩
  lapse χ hχ := (slab_chart.mp P.smooth_n).smoothOn.comp (contDiffOn_fst.prodMk
    ((chart_symm_smooth hχ).1.comp contDiffOn_snd fun _ hz => hz.2))
      fun _ hz => ⟨hc hz.1,mem_univ _⟩
  spatial χ hχ := by
    obtain ⟨hs,h1⟩ := chart_symm_smooth hχ
    have hd : ContDiffOn ℝ ∞ (fun z : Event => fderiv ℝ χ.symm z.2) (Ioo 0 c ×ˢ χ.target) :=
      h1.comp contDiffOn_snd fun _ hz => hz.2
    have hh : ContDiffOn ℝ ∞ (fun z : Event => P.h (z.1,χ.symm z.2)) (Ioo 0 c ×ˢ χ.target) :=
      (slab_chart.mp P.smooth_h).smoothOn.comp
        (contDiffOn_fst.prodMk (hs.comp contDiffOn_snd fun _ hz => hz.2))
        fun _ hz => ⟨hc hz.1,mem_univ _⟩
    refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
    exact ((hh.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
      (hd.clm_apply contDiffOn_const)).congr
        fun z _ => chart_entries χ (fun x => P.h (z.1,x)) z.2 u v

variable {P} {p : times 0 c × X}

theorem slabFoliation_metric (u v : Event) :
    (slabFoliation P hc).metric p u v = P.metric (ι p) u v := rfl

theorem slabFoliation_T (p : times 0 c × X) : ((slabFoliation P hc).T p : Event) = P.T (ι p) := by
  change ((P.n (ι p))⁻¹ • ((1:ℝ),(0:X)) : Event) = ((P.n (ι p))⁻¹,0)
  simp

theorem slabFoliation_box (t : times 0 c) {z : Event} (hz : z ∈ (box t ξ).target) :
    Atlas.coefficients (box t ξ) (slabFoliation P hc).metric z = P.metric z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [(slabFoliation P hc).box_formula t identity_atlas hz,P.metric_apply,
    NormalFoliation.Data.spatialIn,BoundaryOptics.scalar_chart]
  rfl

include hc in
theorem slab_around (p : times 0 c × X) : P.slab ∈ 𝓝 (ι p) :=
  prod_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds p.1.property) hc) univ_mem

theorem slabFoliation_christoffel (p : times 0 c × X) :
    Chart.christoffel (Atlas.coefficients (box p.1 ξ) (slabFoliation P hc).metric) (ι p) =
      P.Γ (ι p) := by
  have hm : ι p ∈ (box p.1 ξ).target := (box p.1 ξ).map_source (in_box p)
  have he : Atlas.coefficients (box p.1 ξ) (slabFoliation P hc).metric =ᶠ[𝓝 (ι p)] P.metric := by
    filter_upwards [(box p.1 ξ).open_target.mem_nhds hm] with z hz using slabFoliation_box hc _ hz
  rw [SlabMetric.Γ,fderivWithin_of_mem_nhds (slab_around hc p),← he.fderiv_eq,
    ← slabFoliation_box hc p.1 hm]
  rfl

/-- The connection of the foliation is the connection of the slab. -/
theorem slabFoliation_cov {Y : TangentField Event (times 0 c × X)} {y : Event → Event}
    (hY : MDifferentiableAt A₀ (A₀).tangent (T% Y) p) (he : ∀ q, Y q = y (ι q)) (v : Event) :
    (slabFoliation P hc).smooth.vectorDerivative Y p v = P.cov y (ι p) v := by
  let χ := box p.1 ξ
  have hb := in_box p
  have hc' := box_atlas p.1 identity_atlas
  have hh : Atlas.vectorCoords χ Y =ᶠ[𝓝 (ι p)] y := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hb)] with x hx
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hx
    rw [Atlas.vectorCoords_apply hc' hq,box_id]
    exact he q
  have hv := (slabFoliation P hc).smooth.vectorDerivative_inChart hc' hb hY v
  rw [box_id,box_id,box_id,he] at hv
  change _ = fderiv ℝ (Atlas.vectorCoords χ Y) (ι p) v +
    Chart.christoffel (Atlas.coefficients χ (slabFoliation P hc).metric) (ι p) v (y (ι p)) at hv
  rw [hh.fderiv_eq,slabFoliation_christoffel] at hv
  rw [SlabMetric.cov_apply,fderivWithin_of_mem_nhds (slab_around hc p)]
  exact hv

/-- The second form of the foliation is the one of the slab. -/
theorem slabFoliation_second (p : times 0 c × X) (u v : X) :
    (slabFoliation P hc).second p.1 p.2 u v = shape P (ι p) u v := by
  rw [(slabFoliation P hc).second_apply,shape_apply,slabFoliation_cov hc
    ((slabFoliation P hc).T_smooth.mdifferentiable (by simp) p) (slabFoliation_T hc)]
  rfl

end Foliation

/-- **Definition `st:fd038-2:normal`.** The slab is `[0,a] × ℝ³` and the metric is
`-n² dt² + g`. The fields n and g are smooth up to the two time faces. -/
structure VacuumChart where
  a : ℝ
  pos : 0 < a
  space : SlabMetric (Time.Domain.closedInterval pos)
  lapse_le : ∀ p ∈ space.slab, space.n p ≤ 1
  vacuum : space.lorentzian.toSmoothMetric.Vacuum
  maximal : ∀ p ∈ space.slab, shapeTrace space p = 0

namespace VacuumChart

variable (V : VacuumChart)

/-- The interval `[0,a]`. -/
abbrev J : Time.Domain := Time.Domain.closedInterval V.pos

theorem mem {t : ℝ} (ht : t ∈ Icc 0 V.a) (x : X) : (t,x) ∈ V.space.slab := ⟨ht,mem_univ x⟩

/-- The coefficients are smooth on the closed slab, with the stated values. -/
theorem coefficients :
    ContDiffOn ℝ ∞ V.space.n (Icc 0 V.a ×ˢ univ) ∧ ContDiffOn ℝ ∞ V.space.h (Icc 0 V.a ×ˢ univ) ∧
    ∀ t ∈ Icc 0 V.a, ∀ x, V.space.n (t,x) ∈ Ioc 0 1 ∧
      (∀ v w, V.space.h (t,x) v w = V.space.h (t,x) w v) ∧
      ∀ v, v ≠ 0 → 0 < V.space.h (t,x) v v :=
  ⟨(Coulomb.slab_smooth_iff V.pos).mp V.space.smooth_n,
    (Coulomb.slab_smooth_iff V.pos).mp V.space.smooth_h,fun _ ht x =>
      ⟨⟨V.space.n_pos (V.mem ht x),V.lapse_le _ (V.mem ht x)⟩,V.space.h_symm (V.mem ht x),
        V.space.h_pos (V.mem ht x)⟩⟩

/-- The time gradient is `-n⁻¹T`, and `T = n⁻¹∂_t` is the future unit normal. -/
theorem time_gradient (q : V.J × X) :
    dι q (gradient A V.space.field (cutClock V.J) q) =
      -(V.space.n (incl q))⁻¹ • V.space.T (incl q) ∧
    dι q (normal A V.space.field (cutClock V.J) q) = V.space.T (incl q) ∧
    V.space.temporal.orientation.future q (normal A V.space.field (cutClock V.J) q) :=
  ⟨V.space.clock_gradient q,V.space.normal_eq q,normal_future_oriented V.space.temporal.orientation
    V.space.timelike V.space.temporal.negative_gradient_future q⟩

/-- The tangent space of the leaf `x ↦ (t,x)` is the kernel of dt. -/
theorem leaf_tangent (r : V.J) (x : X) :
    LinearMap.range (mfderiv S A (slice r) x).toLinearMap =
      LinearMap.ker (mvfderiv A (cutClock V.J) (slice r x)).toLinearMap := by
  have hd (v : TangentSpace A (slice r x)) :
      mvfderiv A (cutClock V.J) (slice r x) v = (dι (slice r x) v).1 := by
    have h := SlabMetric.restrict_deriv (P := V.space) (q := slice r x) (F := Prod.fst)
      differentiableWithinAt_fst v
    rw [fderivWithin_fst (V.space.unique _ (incl_mem _))] at h
    exact h
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact (hd _).trans (congrArg Prod.fst (slice_deriv r x w))
  · intro hv
    refine ⟨(dι (slice r x) v).2,(incl_invertible (slice r x)).injective ?_⟩
    exact (slice_deriv r x _).trans (Prod.ext ((hd v).symm.trans hv).symm rfl)

/-- The normal foliation on the open product `(0,a) × ℝ³`. -/
def foliation : NormalFoliation.Data (E := X) (times 0 V.a) X :=
  slabFoliation V.space Ioo_subset_Icc_self

/-- The foliation has the metric, the unit normal and the second form of the slab. -/
theorem foliation_eq (p : times 0 V.a × X) :
    (∀ u v : Event, V.foliation.metric p u v = V.space.metric (ι p) u v) ∧
    (V.foliation.T p : Event) = V.space.T (ι p) ∧
    ∀ u v : X, V.foliation.second p.1 p.2 u v = shape V.space (ι p) u v :=
  ⟨slabFoliation_metric _,slabFoliation_T _ p,slabFoliation_second _ p⟩

theorem closure_interior : V.space.slab ⊆ closure (interior V.space.slab) := by
  change Icc 0 V.a ×ˢ univ ⊆ closure (interior (Icc 0 V.a ×ˢ univ))
  rw [interior_prod_eq,interior_univ,closure_prod_eq,interior_Icc,closure_univ,
    closure_Ioo V.pos.ne]

/-- An identity between smooth fields extends from the open product to the caps, together with
all derivatives. -/
theorem extend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : Event → F}
    (hf : ChartSmooth V.space.slab f) (hh : ChartSmooth V.space.slab h)
    (he : ∀ t ∈ Ioo 0 V.a, ∀ x, f (t,x) = h (t,x)) :
    EqOn f h V.space.slab ∧
      EqOn (fderivWithin ℝ f V.space.slab) (fderivWithin ℝ h V.space.slab) V.space.slab := by
  have hi : EqOn f h (interior V.space.slab) := by
    change EqOn f h (interior (Icc 0 V.a ×ˢ univ))
    rw [interior_prod_eq,interior_univ,interior_Icc]
    exact fun z hz => he z.1 hz.1 z.2
  exact ⟨hf.extend_identity hh V.closure_interior hi,
    hf.deriv_unique hh V.space.unique V.closure_interior hi⟩

variable {V} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)

/-- The adapted-frame setting of a smooth spatial orthonormal frame, with `e₀ = T`. The matrices
`A_μ`, the second form and the acceleration are the ones of `Connection.Setting`. -/
def setting : Setting A V.space.field (cutClock V.J) := h.setting V.maximal

/-- The frame, the acceleration `D_T T` with its components `a_i`, and the second form in the
coordinates of the slab. -/
theorem setting_fields (q : V.J × X) :
    dι q ((setting h).e 0 q) = V.space.T (incl q) ∧
    (∀ i, dι q ((setting h).e i.succ q) = ((0:ℝ),E i (incl q))) ∧
    dι q ((setting h).acceleration q) =
      V.space.cov V.space.T (incl q) (V.space.T (incl q)) ∧
    (∀ i, (setting h).a i q = V.space.metric (incl q)
      (V.space.cov V.space.T (incl q) (V.space.T (incl q))) ((0:ℝ),E i (incl q))) ∧
    ∀ i j, (setting h).k i j q = shape V.space (incl q) (E i (incl q)) (E j (incl q)) := by
  have hi (i : Fin 3) : dι q ((setting h).e i.succ q) = ((0:ℝ),E i (incl q)) :=
    (h.chart V.maximal).frame_eq i q
  have ha : dι q ((setting h).acceleration q) =
      V.space.cov V.space.T (incl q) (V.space.T (incl q)) :=
    (SlabMetric.connection (smooth_T V.space) V.space.normal_eq q _).trans
      (congrArg _ (V.space.normal_eq q))
  refine ⟨(congrArg (dι q) (h.basis_zero q)).trans (V.space.normal_eq q),hi,ha,fun i => ?_,
    fun i j => ?_⟩
  · refine (SlabMetric.field_apply _ _).trans ?_
    rw [ha,hi]
  · refine (shape_manifold V.space q _ _).trans ?_
    rw [hi,hi]
    rfl

/-- A Coulomb frame makes the slab a smooth normal product over `[0,a]`. -/
def product (hC : (setting h).Coulomb) : NormalProduct (setting h) 0 V.a where
  le := V.pos.le
  Ω := V.space.slab
  domain := .inl ⟨V.pos,rfl⟩
  chart := h.chart V.maximal
  vacuum := V.vacuum
  coulomb := hC

end VacuumChart
end Curvature.Connection.Temporal
