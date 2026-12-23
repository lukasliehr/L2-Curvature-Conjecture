import Curvature.Optical.FixedFace.Traces.Screen

/-!
# The section connection up to the caps

Lemma `st:fd109-3:screen`. For every section field the screen projection of its spacetime
derivative is the Levi-Civita derivative of `γ_t` along the sections, and the metric connection
`∂_t + nχ^♯` in the direction `∂_tΦ = nL`. Both sides are continuous on the closed cylinder, so the
formulas hold at the caps. The density `J_t = √det γ_t` lies in `[K⁻¹,K]`, which compares the norms.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X slab)
open RaySup (strip)
open ClosedData (times includeInterior)
open NormalFoliation (Data spaceL)
open Chart (Form Lin christoffel koszul christoffel_apply)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}
    {O : Set (ℝ × X)} {W : ℝ × X → X}

/-- The Levi-Civita derivative of `γ_t` along the sections, on the closed cylinder. -/
def nablaP (W : ℝ × X → X) (z : ℝ × X) (v : X) : X :=
  fderivWithin ℝ W (strip S) z (0,v) + christoffel (fun y => H.γ (z.1,y)) z.2 v (W z)

/-- The metric time connection `∂_t + nχ^♯` on the closed cylinder. -/
def nablaT (W : ℝ × X → X) (z : ℝ × X) : X := dtime S W z + H.drift z (W z)

/-- `D_P` is the Levi-Civita derivative of `γ_t` on the sections. -/
theorem section_connection (hO : IsOpen O) (hs : O ⊆ openStrip S) (hW : ContDiffOn ℝ 1 W O)
    (hz : z ∈ O) (v : X) : (H.optical.screen.fibre (H.pt z)).proj
      (AlongMap.D a.smooth (0,v) (fun y => H.interior.Z y (W y)) z) =
        H.interior.Z z (H.nablaP W z v) := by
  rw [← H.Z_tan (hs hz),H.coeff_field hO hs hW hz,H.coeff_sect (hs hz),nablaP,
    fderivWithin_of_mem_nhds (strip_nhds (hs hz))]

/-- The projected derivative in the direction `∂_tΦ = nL` is `∂_t + nχ^♯`. -/
theorem time_connection (hO : IsOpen O) (hs : O ⊆ openStrip S) (hW : ContDiffOn ℝ 1 W O)
    (hz : z ∈ O) : (H.optical.screen.fibre (H.pt z)).proj
      (AlongMap.D a.smooth (1,0) (fun y => H.interior.Z y (W y)) z) =
        H.interior.Z z (H.nablaT W z) := by
  rw [← H.Z_tan (hs hz),H.coeff_field hO hs hW hz,H.coeff_time (hs hz),nablaT,dtime,
    fderivWithin_of_mem_nhds (strip_nhds (hs hz))]

/-- The time connection respects `γ_t` at every time, including both caps. -/
theorem time_metric (hz : z ∈ strip S) {W' : ℝ × X → X} (hW : ContDiffOn ℝ ∞ W (strip S))
    (hW' : ContDiffOn ℝ ∞ W' (strip S)) :
    HasDerivWithinAt (fun t => H.γ (t,z.2) (W (t,z.2)) (W' (t,z.2)))
      (H.γ z (H.nablaT W z) (W' z) + H.γ z (W z) (H.nablaT W' z)) (Icc 0 S) z.1 := by
  refine (((ray_time H.gamma_smooth hz).clm_apply (ray_time hW hz)).clm_apply
    (ray_time hW' hz)).congr_deriv ?_
  have h₁ := H.gamma_time hz (W z) (W' z)
  have h₂ := H.drift_pair hz (W z) (W' z)
  have h₃ := H.drift_pair hz (W' z) (W z)
  rw [H.chi_symm hz (W' z) (W z),← H.gamma_symm hz (W z)] at h₃
  simp only [nablaT,map_add,add_apply]
  change dtime S H.γ z (W z) (W' z) + H.γ z (dtime S W z) (W' z) +
    H.γ z (W z) (dtime S W' z) = _
  linarith

private theorem koszul_smooth {s : Set (ℝ × X)} {d : ℝ × X → Lin X (Form X)}
    (hd : ContDiffOn ℝ ∞ d s) : ContDiffOn ℝ ∞ (fun z => koszul (d z)) s := by
  let L' : Lin (Lin X (Lin X (Lin X ℝ))) (Lin X (Lin X (Lin X ℝ))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X (Lin X ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  let L : Lin (Lin X (Lin X ℝ)) (Lin X (Lin X ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun _ : ℝ × X => L) s := contDiffOn_const
  exact ((hd.add hf).sub (hL.clm_comp hf)).const_smul (1 / 2 : ℝ)

theorem nablaP_smooth (hW : ContDiffOn ℝ ∞ W (strip S)) (v : X) :
    ContDiffOn ℝ ∞ (fun z => H.nablaP W z v) (strip S) := by
  have hu := strip_unique H.time.1
  have hd : ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ H.γ (strip S) z).comp (spaceL X))
      (strip S) := (H.gamma_smooth.fderivWithin hu (by simp)).clm_comp contDiffOn_const
  refine ((hW.fderivWithin hu (by simp)).clm_apply contDiffOn_const).add ?_
  refine (H.inverse_smooth.clm_apply (((koszul_smooth hd).clm_apply
    (contDiffOn_const (c := v))).clm_apply hW)).congr fun z hz => ?_
  rw [christoffel_apply,H.leaf_deriv hz]

theorem nablaT_smooth (hW : ContDiffOn ℝ ∞ W (strip S)) :
    ContDiffOn ℝ ∞ (H.nablaT W) (strip S) :=
  (dtime_smooth H.time.1 hW).add (H.drift_smooth.clm_apply hW)

/-- Read at the caps by continuity, `D_P` is the Levi-Civita derivative of `γ_t` there. -/
theorem section_caps (hW : ContDiffOn ℝ ∞ W (strip S)) (v : X) :
    EqOn (closed S fun z => H.tan z
      (AlongMap.D a.smooth (0,v) (fun y => H.interior.Z y (W y)) z))
      (fun z => H.nablaP W z v) (strip S) :=
  closed_eqOn H.time.1 (H.nablaP_smooth hW v).continuousOn fun z hz => by
    rw [H.coeff_field openStrip_open Subset.rfl ((hW.mono openStrip_sub).of_le (by simp)) hz,
      H.coeff_sect hz,nablaP,fderivWithin_of_mem_nhds (strip_nhds hz)]

/-- Read at the caps by continuity, the time connection is `∂_t + nχ^♯` there. -/
theorem time_caps (hW : ContDiffOn ℝ ∞ W (strip S)) :
    EqOn (closed S fun z => H.tan z
      (AlongMap.D a.smooth (1,0) (fun y => H.interior.Z y (W y)) z)) (H.nablaT W) (strip S) :=
  closed_eqOn H.time.1 (H.nablaT_smooth hW).continuousOn fun z hz => by
    rw [H.coeff_field openStrip_open Subset.rfl ((hW.mono openStrip_sub).of_le (by simp)) hz,
      H.coeff_time hz,nablaT,dtime,fderivWithin_of_mem_nhds (strip_nhds hz)]

/-! ### Area and norms -/

/-- The density is `J_t = √det γ_t`, and `K⁻¹ ≤ J_t ≤ K`. -/
theorem area_density (hz : z ∈ strip S) :
    H.plane.J z = √(Matrix.of fun i j : Fin 2 =>
      H.γ z (Sobolev.axis i) (Sobolev.axis j)).det ∧
    K⁻¹ ≤ H.plane.J z ∧ H.plane.J z ≤ K := by
  refine ⟨?_,H.plane.density z⟩
  change √(Matrix.of fun i j : Fin 2 => (H.sections z.1).g z.2 _ _).det = _
  rw [H.sections_eq hz.1]

/-- The norms for `dt dy` and `dt dA_t`, and for `dy` and `dA_t` at every time, are bounded by
`K^{1/p}` times one another. -/
theorem norm_comparison {G : Type*} [NormedAddCommGroup G] (p : ℝ≥0∞) :
    (∀ f : ℝ × X → G,
      eLpNorm f p H.plane.μ ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p (slab S) ∧
      eLpNorm f p (slab S) ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p H.plane.μ) ∧
    ∀ (t : ℝ) (f : X → G),
      eLpNorm f p (H.plane.area t) ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p (H.plane.area t) :=
  ⟨fun f => Sharp.Frame.slab_norm H.plane.P f p,
    fun t f => Sharp.Frame.leaf_norm (H.plane.P t) f p⟩

end Curvature.Optical.FixedFace.Traces.Face
