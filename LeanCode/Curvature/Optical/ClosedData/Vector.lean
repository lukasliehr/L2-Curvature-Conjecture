import Curvature.Optical.ClosedData.Projection

/-!
# Spacetime vector derivatives in closed product charts

Use `SmoothMetric.vectorDerivative_inChart` on the open optical domain.
The continuous chart jets and a fixed-coordinate time limit then give
the same derivative in any two product charts at an included endpoint.
-/

open Filter Set Manifold IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {χ ξ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E

structure Vector (d : ClosedData a c E M) where
  Y : TangentField (ℝ × E) (times a c × M)
  smooth : SmoothOn Y (includeInterior ⁻¹' d.Ω)
  rep : OpenPartialHomeomorph M E → (ℝ × E) → (ℝ × E)
  regular : ∀ χ ∈ maximalAtlas S ∞ M, ∀ p ∈ d.domain, p.2 ∈ χ.source →
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (rep χ)
  agrees : ∀ χ (hχ : χ ∈ maximalAtlas S ∞ M), ∀ q : times a c × M,
    includeInterior q ∈ d.Ω → ∀ hx : q.2 ∈ χ.source,
    rep χ (coords χ (includeInterior q)) = linear hχ hx (Y q)

namespace Vector

variable (f : Vector d)

theorem open_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (v : TangentSpace A q) :
    d.covIn χ (f.rep χ) (coords χ (includeInterior q)) (linear hχ hx v) =
      linear hχ hx (d.ambient.smooth.vectorDerivative f.Y q v) := by
  let X := box q.1 χ
  have hb : q ∈ X.source := by rw [show X = _ from rfl,box_source]; exact ⟨mem_univ _,hx⟩
  have ha := box_atlas q.1 hχ
  have hd (w : TangentSpace A q) : differential ha hb w = linear hχ hx w :=
    box_deriv q.1 hχ hb w
  have hx' : X q ∈ X.target ∩ X.symm ⁻¹' (includeInterior ⁻¹' d.Ω) :=
    ⟨X.map_source hb,by rw [mem_preimage,X.left_inv hb]; exact hq⟩
  have hn := (X.isOpen_inter_preimage_symm d.interior.isOpen).mem_nhds hx'
  have he : f.rep χ =ᶠ[𝓝 (X q)] vectorCoords X f.Y := by
    filter_upwards [hn] with z hz
    obtain ⟨r,hr,rfl⟩ := X.surjOn hz.1
    have hr' : includeInterior r ∈ d.Ω := by
      have hh := hz.2
      rwa [mem_preimage,X.left_inv hr] at hh
    rw [vectorCoords_apply ha hr,box_deriv q.1 hχ]
    exact f.agrees χ hχ r hr' hr.2
  have hv := d.ambient.smooth.vectorDerivative_inChart ha hb
    ((f.smooth.contMDiffAt (d.interior.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)) v
  have hΓ := d.Γ_eq (isOpen_Ioo.prod χ.open_target)
    (show X q ∈ cylinder a c E ∩ (Ioo a c ×ˢ χ.target) from
      ⟨mem (Ioo_subset_Icc_self q.1.property),q.1.property,χ.map_source hx⟩)
    (d.ambient.block q.1 hχ).ambient.smooth
    (fun _ hw => (d.metricIn_box q.1 hχ hw.2).symm)
  have hc : cylinder a c E ∈ 𝓝 (X q) :=
    prod_mem_nhds (Icc_mem_nhds q.1.property.1 q.1.property.2) univ_mem
  change d.covIn χ (f.rep χ) (X q) (linear hχ hx v) = _
  rw [covIn_apply,fderivWithin_of_mem_nhds hc,he.fderiv_eq,hΓ,
    ← hd,← hd,hv,he.eq_of_nhds,vectorCoords_apply ha hb]

theorem change (hχ : χ ∈ maximalAtlas S ∞ M) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source)
    (v : ℝ × TangentSpace S p.2) :
    linear hξ hy ((linear hχ hx).symm
      (d.covIn χ (f.rep χ) (coords χ p) (linear hχ hx v))) =
      d.covIn ξ (f.rep ξ) (coords ξ p) (linear hξ hy v) := by
  let W := Ioo a c ∩ (fun t => (t,p.2)) ⁻¹' d.Ω
  have hc : p.1 ∈ closure W := by
    refine (d.isOpen.preimage (continuous_id.prodMk continuous_const)).closure_inter ⟨?_,hp.2⟩
    rw [closure_Ioo d.lt.ne]
    exact hp.1.1
  have hf {ρ : OpenPartialHomeomorph M E} (hρ : ρ ∈ maximalAtlas S ∞ M)
      (hz : p.2 ∈ ρ.source) :
      ContinuousWithinAt (fun t => d.covIn ρ (f.rep ρ) (t,ρ p.2) (linear hρ hz v)) W p.1 := by
    have H := d.covIn_ext hρ hp.1 hz (f.regular ρ hρ p hp hz)
    have h := (H.regular (mem hp.1.1)).continuousWithinAt
    exact (h.comp (f := fun t => (t,ρ p.2)) (continuousWithinAt_id.prodMk continuousWithinAt_const)
      (s := W) (fun _ ht => mem (Ioo_subset_Icc_self ht.1))).clm_apply continuousWithinAt_const
  let L : D →ₗ[ℝ] D := (linear hξ hy).toLinearMap.comp (linear hχ hx).symm.toLinearMap
  have h := (L.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (hf hχ hx)).sub (hf hξ hy)
  apply sub_eq_zero.mp
  apply h.eq_const_of_mem_closure hc
  intro t ht
  let r : times a c × M := (⟨t,ht.1⟩,p.2)
  have he := f.open_chart hχ (q := r) ht.2 hx v
  have he' := f.open_chart hξ (q := r) ht.2 hy v
  change linear hξ hy ((linear hχ hx).symm (d.covIn χ (f.rep χ)
    (coords χ (includeInterior r)) (linear hχ hx v))) -
    d.covIn ξ (f.rep ξ) (coords ξ (includeInterior r)) (linear hξ hy v) = 0
  rw [he,he',LinearEquiv.symm_apply_apply,sub_self]

def derivative (p : ℝ × M) : Module.End ℝ (ℝ × TangentSpace S p.2) :=
  let χ := chartAt E p.2
  let C := linear (chart_mem_maximalAtlas (I := S) (n := ∞) p.2) (mem_chart_source E p.2)
  C.symm.toLinearMap.comp ((d.covIn χ (f.rep χ) (coords χ p)).toLinearMap.comp C.toLinearMap)

theorem derivative_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : ℝ × TangentSpace S p.2) :
    linear hχ hx (f.derivative p v) =
      d.covIn χ (f.rep χ) (coords χ p) (linear hχ hx v) :=
  f.change (chart_mem_maximalAtlas p.2) hχ hp (mem_chart_source E p.2) hx v

theorem derivative_interior (hq : includeInterior q ∈ d.Ω) (v : TangentSpace A q) :
    f.derivative (includeInterior q) v = d.ambient.smooth.vectorDerivative f.Y q v := by
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) q.2
  have hx := mem_chart_source E q.2
  apply (linear hχ hx).injective
  exact (f.derivative_coordinates hχ (d.interior_mem hq) hx v).trans (f.open_chart hχ hq hx v)

end Vector

variable (d)

theorem T_interior (q : times a c × M) : d.T (includeInterior q) = d.ambient.T q := by
  change ((d.ambient.lapseValue q)⁻¹,(0 : TangentSpace S q.2)) =
    ((d.ambient.lapseValue q)⁻¹ * 1,(d.ambient.lapseValue q)⁻¹ • (0 : TangentSpace S q.2))
  rw [mul_one,smul_zero]

theorem L_interior (hq : includeInterior q ∈ d.Ω) : d.L (includeInterior q) = d.interior.L q := by
  rw [L,d.T_interior,d.V_interior hq]
  rfl

theorem B_interior (hq : includeInterior q ∈ d.Ω) : d.B (includeInterior q) = d.interior.B q := by
  rw [B,d.T_interior,d.V_interior hq]
  rfl

def outgoing : Vector d where
  Y := d.interior.L
  smooth := d.interior.phase.smooth_L
  rep := d.LIn
  regular _ hχ _ hp hx := d.LIn_ext hχ hp hx
  agrees _ hχ q hq hx := by
    rw [← d.linear_L hχ (d.interior_mem hq) hx,d.L_interior hq]
    rfl

def incoming : Vector d where
  Y := d.interior.B
  smooth := d.interior.phase.smooth_Lbar
  rep := d.BIn
  regular _ hχ _ hp hx := d.BIn_ext hχ hp hx
  agrees _ hχ q hq hx := by
    rw [← d.linear_B hχ (d.interior_mem hq) hx,d.B_interior hq]
    rfl

def timeVector : Vector d where
  Y := d.ambient.T
  smooth := d.ambient.T_smooth.contMDiffOn
  rep := d.TIn
  regular _ hχ _ hp hx := d.TIn_ext hχ hp.1 hx
  agrees _ hχ q _ hx := by
    rw [← d.linear_T (p := includeInterior q) hχ hx,d.T_interior]
    rfl

def spatialVector : Vector d where
  Y := d.interior.V
  smooth := d.interior.phase.smooth_N
  rep χ z := (0,d.VIn χ z)
  regular _ hχ _ hp hx := (d.VIn_ext hχ hp hx).smooth_comp
    (u := fun y => ((0:ℝ),y)) (mem hp.1.1) (contDiff_const.prodMk contDiff_id)
  agrees _ hχ q hq hx := by
    rw [← d.linear_V hχ (d.interior_mem hq) hx,d.V_interior hq]
    rfl

end Curvature.Optical.ClosedData
