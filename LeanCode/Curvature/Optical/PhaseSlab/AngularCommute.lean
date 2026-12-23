import Curvature.Optical.PhaseSlab.RoundHessian

/-!
# Spacetime derivatives of the angular derivatives of the phase

For `st:geometry-scope:phase-values`. The radial extension of the angle turns the phase into a
function of a point of the slab and of `y ∈ ℝ³ ∖ {0}`, smooth up to the caps. The spacetime
differential commutes with the derivatives in y. This gives the interchange with `d_ω` and with
the round Hessian, since both are combinations of derivatives in y at fixed angle.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Dispersive (angularD line_deriv angularD_of_line)
open Initial.Coercivity (radial radial_smooth radial_unit symbol)
open Slab (side coord)

/-- The radial extension is smooth away from the origin. -/
theorem radial_smooth_at {x : Space} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ,Space) (𝓡 2) ∞ radial x := by
  have hn : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hr : radial = radial ∘ fun y : Space => ‖x‖⁻¹ • y := funext fun y => by
    by_cases hy : y = 0
    · rw [Function.comp_apply,hy,smul_zero]
    · have hs : ‖x‖⁻¹ • y ≠ 0 := smul_ne_zero hn.ne' hy
      apply Subtype.ext
      rw [Function.comp_apply,radial,radial,dif_neg hy,dif_neg hs]
      change ‖y‖⁻¹ • y = ‖‖x‖⁻¹ • y‖⁻¹ • ‖x‖⁻¹ • y
      rw [norm_smul,Real.norm_of_nonneg hn.le,smul_smul,mul_inv,mul_right_comm,
        inv_mul_cancel₀ hn.ne',one_mul]
  have hv : ‖x‖⁻¹ • x = (radial x).val := by rw [radial,dif_neg hx]
  have h : ContMDiffAt 𝓘(ℝ,Space) (𝓡 2) ∞ radial (‖x‖⁻¹ • x) := hv ▸ radial_smooth (radial x)
  have hm : ContDiff ℝ ∞ fun y : Space => ‖x‖⁻¹ • y := contDiff_const_smul _
  rw [hr]
  exact h.comp x hm.contMDiff.contMDiffAt

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere))
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {θ : Sphere}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The product of the slab with a chart and the directions `y ≠ 0`. -/
def directionPatch (J : Time.Domain) (χ : OpenPartialHomeomorph M E) : Patch (ℝ × E) Space :=
  NormalSlab.patch J χ (isOpen_compl_singleton : IsOpen ({(0:Space)}ᶜ))

/-- The phase in a spatial chart, extended radially in the angle. -/
def directionPhase (χ : OpenPartialHomeomorph M E) (q : (ℝ × E) × Space) : ℝ :=
  P.u (q.1.1,χ.symm q.1.2,radial q.2)

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem mem_direction {z : ℝ × E} (h : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) (θ : Sphere) :
    (z,θ.val) ∈ (directionPatch J χ).R :=
  ⟨mem_patchK.mpr h,ne_zero_of_mem_unit_sphere θ⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem directionPhase_smooth (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) :
    (directionPatch J χ).Smooth (directionPhase P χ) := by
  rintro ⟨⟨t,x⟩,y⟩ ⟨hz,hy⟩
  have hz' := mem_patchK.mp hz
  let ψ := chartAt (EuclideanSpace ℝ (Fin 2)) (radial y)
  have hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas _
  have hs : radial y ∈ ψ.source := mem_chart_source _ _
  have h := P.smooth χ hχ ψ hψ t hz'.1 _ (χ.map_target hz'.2) _ ⟨hs,mem_univ _⟩
  rw [χ.right_inv hz'.2] at h
  have hr : ContDiffAt ℝ ∞ (ψ ∘ radial) y :=
    ((contMDiffAt_of_mem_maximalAtlas hψ hs).comp y (radial_smooth_at hy)).contDiffAt
  have ha : ContDiffWithinAt ℝ ∞ (fun q : (ℝ × E) × Space => (q.1.1,q.1.2,ψ (radial q.2)))
      (directionPatch J χ).R ((t,x),y) :=
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk
      (hr.comp ((t,x),y) contDiffAt_snd))).contDiffWithinAt
  have hc := ContDiffWithinAt.comp (t := side J.carrier (E × EuclideanSpace ℝ (Fin 2)))
    (g := fun z : ℝ × E × EuclideanSpace ℝ (Fin 2) => P.u (z.1,χ.symm z.2.1,ψ.symm z.2.2))
    ((t,x),y) (h.regular ⟨hz'.1,mem_univ _⟩) ha
    fun q hq => ⟨(mem_patchK.mp hq.1).1,mem_univ _⟩
  have hn : ∀ᶠ q in 𝓝 (((t,x),y) : (ℝ × E) × Space), radial q.2 ∈ ψ.source :=
    ((radial_smooth_at hy).continuousAt.comp (f := Prod.snd) (x := (((t,x),y) : (ℝ × E) × Space))
      continuousAt_snd).eventually (ψ.open_source.eventually_mem hs)
  refine hc.congr_of_eventuallyEq_of_mem ?_ ⟨hz,hy⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with q hq
  change P.u (q.1.1,χ.symm q.1.2,radial q.2) = P.u (q.1.1,χ.symm q.1.2,ψ.symm (ψ (radial q.2)))
  rw [ψ.left_inv hq]

/-- At a fixed point the radially extended phase is smooth in y. -/
theorem fibre_direction (hp : p.1 ∈ J.carrier) (θ : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => P.phase ν p) θ := phase_smooth P hp (mem_univ θ)

/-- The angular differential of the phase as a derivative in y. -/
theorem angularD_direction {z : ℝ × E} (hz : z.1 ∈ J.carrier) (θ : Sphere) (a : planeAt θ) :
    angularD (fun ν => P.phase ν (z.1,χ.symm z.2)) θ a =
      dot a.val (directionPhase P χ) (z,θ.val) :=
  angularD_radial (fibre_direction P (p := (z.1,χ.symm z.2)) hz θ) a

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The round Hessian of the phase through derivatives in y. -/
theorem roundH_direction (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) {z : ℝ × E}
    (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) (θ : Sphere) (a c : planeAt θ) :
    roundH (fun ν => P.phase ν (z.1,χ.symm z.2)) θ a c =
      dot a.val (dot c.val (directionPhase P χ)) (z,θ.val) -
        dot (symbol θ.val a.val c.val) (directionPhase P χ) (z,θ.val) := by
  have hf := directionPhase_smooth P hχ
  have hq := mem_direction (J := J) hz θ
  have hs : ContDiffOn ℝ ∞ (fun y => directionPhase P χ (z,y)) {(0:Space)}ᶜ :=
    ContDiffOn.comp (g := directionPhase P χ) hf (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy => ⟨hq.1,hy⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y => directionPhase P χ (z,y)) θ.val :=
    ((hs.contDiffAt (isOpen_compl_singleton.mem_nhds hq.2)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fderiv ℝ fun y => directionPhase P χ (z,y)) θ.val a.val c.val - _ =
    fderiv ℝ (fun y => fderiv ℝ (fun y => directionPhase P χ (z,y)) y c.val) θ.val a.val - _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]
  rfl

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem fixed_direction {f : (ℝ × E) × Space → ℝ} (hf : (directionPatch J χ).Smooth f)
    (θ : Sphere) : ContDiffOn ℝ ∞ (fun z => f (z,θ.val)) (region J χ) :=
  ContDiffOn.comp (g := f) hf (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hz => mem_direction ⟨hz.1.1,hz.2.2⟩ θ

/-- `d_au` is smooth on the slab. -/
theorem smooth_angular (θ : Sphere) (a : planeAt θ) :
    SmoothFunction J E (fun q => angularD (fun ν => P.phase ν q) θ a) := fun χ hχ => by
  exact (fixed_direction ((directionPhase_smooth P hχ).dot a.val) θ).congr fun z hz =>
    angularD_direction P hz.1.1 θ a

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `(∇^σd_ωu)_ab` is smooth on the slab. -/
theorem smooth_hessian (θ : Sphere) (a c : planeAt θ) :
    SmoothFunction J E (fun q => roundH (fun ν => P.phase ν q) θ a c) := fun χ hχ => by
  have hf := directionPhase_smooth P hχ
  exact ((fixed_direction ((hf.dot c.val).dot a.val) θ).sub
    (fixed_direction (hf.dot (symbol θ.val a.val c.val)) θ)).congr fun z hz =>
      roundH_direction P hχ ⟨hz.1.1,hz.2.2⟩ θ a c

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem coords_target (hp : p.1 ∈ J.carrier) : (coords (chartAt E p.2) p).1 ∈ J.carrier ∧
    (coords (chartAt E p.2) p).2 ∈ (chartAt E p.2).target :=
  ⟨hp,(chartAt E p.2).map_source (mem_chart_source E p.2)⟩

/-- The spacetime differential of the phase is smooth in the angle. -/
theorem diff_smooth_angle (hp : p.1 ∈ J.carrier) (θ : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Lin (ℝ × E) ℝ) ∞ (fun ν => diff (E := E) J (P.phase ν) p) θ := by
  have hχ : chartAt E p.2 ∈ maximalAtlas 𝓢 ∞ M := preferred_atlas (E := E) p
  have hs : ContDiffOn ℝ ∞ (fun y : Space => diff (E := E) J (P.phase (radial y)) p) {(0:Space)}ᶜ :=
    ContDiffOn.comp (g := (directionPatch J (chartAt E p.2)).D
      (directionPhase P (chartAt E p.2))) (directionPhase_smooth P hχ).D
      (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨mem_patchK.mpr (coords_target hp),hy⟩
  have h : ContMDiffAt (𝓡 2) 𝓘(ℝ,Lin (ℝ × E) ℝ) ∞
      ((fun y : Space => diff (E := E) J (P.phase (radial y)) p) ∘ fun ν : Sphere => (ν : Space)) θ :=
    (hs.contDiffAt (isOpen_compl_singleton.mem_nhds
      (ne_zero_of_mem_unit_sphere θ))).contMDiffAt.comp θ (position_smooth θ)
  refine h.congr_of_eventuallyEq (.of_forall fun ν => ?_)
  change _ = diff (E := E) J (P.phase (radial ν.val)) p
  rw [radial_unit]

/-- The spacetime differential commutes with `d_ω` at fixed directions. -/
theorem diff_angularD (hp : p.1 ∈ J.carrier) (a : planeAt θ) :
    diff (E := E) J (fun q => angularD (fun ν => P.phase ν q) θ a) p =
      angularD (fun ν => diff (E := E) J (P.phase ν) p) θ a := by
  have hχ : chartAt E p.2 ∈ maximalAtlas 𝓢 ∞ M := preferred_atlas (E := E) p
  have hf := directionPhase_smooth P hχ
  have hq := mem_direction (coords_target (E := E) hp) θ
  have hl : diff (E := E) J (fun q => angularD (fun ν => P.phase ν q) θ a) p =
      (directionPatch J (chartAt E p.2)).D (dot a.val (directionPhase P (chartAt E p.2)))
        (coords (chartAt E p.2) p,θ.val) := by
    refine fderivWithin_congr' (fun z hz => ?_) ⟨hp,mem_univ _⟩
    exact angularD_direction P hz.1 θ a
  rw [hl,← hf.dot_D a.val hq,angularD_radial (diff_smooth_angle P hp θ)]
  rfl

/-- The spacetime differential commutes with the round Hessian at fixed directions. -/
theorem diff_roundH (hp : p.1 ∈ J.carrier) (a c : planeAt θ) :
    diff (E := E) J (fun q => roundH (fun ν => P.phase ν q) θ a c) p =
      roundH (fun ν => diff (E := E) J (P.phase ν) p) θ a c := by
  have hχ : chartAt E p.2 ∈ maximalAtlas 𝓢 ∞ M := preferred_atlas (E := E) p
  have hf := directionPhase_smooth P hχ
  have hq := mem_direction (coords_target (E := E) hp) θ
  let Q := directionPatch J (chartAt E p.2)
  let f := directionPhase P (chartAt E p.2)
  have h₁ := ((hf.dot c.val).dot a.val).hasD hq
  have h₂ := (hf.dot (symbol θ.val a.val c.val)).hasD hq
  have hl : HasFDerivWithinAt (coord (chartAt E p.2)
      (fun q => roundH (fun ν => P.phase ν q) θ a c))
      (Q.D (dot a.val (dot c.val f)) (coords (chartAt E p.2) p,θ.val) -
        Q.D (dot (symbol θ.val a.val c.val) f) (coords (chartAt E p.2) p,θ.val))
      (side J.carrier E) (coords (chartAt E p.2) p) := by
    refine (h₁.sub h₂).congr_of_eventuallyEq ?_ (roundH_direction P hχ (coords_target hp) θ a c)
    filter_upwards [Patch.nhdsK hq] with z hz
    exact roundH_direction P hχ (mem_patchK.mp hz) θ a c
  have hs := side_unique J E (coords (chartAt E p.2) p) ⟨hp,mem_univ _⟩
  rw [diff,hl.fderivWithin hs,← (hf.dot c.val).dot_D a.val hq,
    ← hf.dot_D (symbol θ.val a.val c.val) hq,
    ← Patch.dot_congr a.val (fun q hq => hf.dot_D c.val hq) hq]
  have hd : ContDiffOn ℝ ∞ (fun y : Space => Q.D f (coords (chartAt E p.2) p,y)) {(0:Space)}ᶜ :=
    ContDiffOn.comp (g := Q.D f) hf.D (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy => ⟨hq.1,hy⟩
  have hd' : DifferentiableAt ℝ (fderiv ℝ fun y => Q.D f (coords (chartAt E p.2) p,y)) θ.val :=
    ((hd.contDiffAt (isOpen_compl_singleton.mem_nhds hq.2)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ (fun y => Q.D f (coords (chartAt E p.2) p,y)) y c.val)
    θ.val a.val - _ = fderiv ℝ (fderiv ℝ fun y => Q.D f (coords (chartAt E p.2) p,y))
      θ.val a.val c.val - _
  rw [fderiv_clm_apply hd' (differentiableAt_const _)]
  simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]
  rfl

end Curvature.Optical.PhaseSlab
