import Curvature.Optical.FixedFace.Traces.Fields

/-!
# Relations between the signed fields on an incoming face

For `st:fd109-3:face` and `st:a19-ordinary-incoming:estimates`. The signed frame identities hold in
the interior and extend to the caps by continuity. The chain rule along `Φ` turns `nL` into `∂_t`
and the screen derivative into the derivative along the sections. In particular
`∂_t q_b = -2b(nρ) + F_b` with `F_b = -2nb ζ·(ζ+2κ̄)` on the closed cylinder.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open ClosedData (times includeInterior)
open NormalFoliation (Data spaceL)
open Chart (Form)
open Tensor (oneFormEquiv)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}

/-! ### Values in the interior -/

theorem delta_inner (hz : z ∈ openStrip S) :
    H.read H.optical.delta z = H.optical.delta (H.pt z) := closed_inner H.delta_local hz

theorem q_inner (hz : z ∈ openStrip S) : H.read H.optical.q z = H.optical.q (H.pt z) :=
  closed_inner H.q_local hz

theorem Bb_inner (hz : z ∈ openStrip S) : H.read (act H.optical.B H.optical.b) z =
    act H.optical.B H.optical.b (H.pt z) := closed_inner H.Bb_local hz

theorem kappa_inner (hz : z ∈ openStrip S) :
    H.read₁ H.optical.kappa z = H.pull₁ H.optical.kappa z := closed_inner H.kappa_local hz

theorem kP_inner (hz : z ∈ openStrip S) :
    H.read₂ H.optical.kP z = H.pull₂ H.optical.kP z := closed_inner H.kP_local hz

theorem b_pos (hz : z ∈ strip S) : 0 < H.read H.optical.b z := (H.b_range hz).1

/-! ### The chain rule along the face -/

theorem chain (hz : z ∈ openStrip S) {u : times 0 S × M → ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) u (H.pt z)) {g : ℝ × X → ℝ}
    (hg : ∀ w ∈ openStrip S, g w = u (H.pt w)) (v : ℝ × X) :
    fderivWithin ℝ g (strip S) z v =
      mvfderiv 𝓘(ℝ,ℝ × E) u (H.pt z) (mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z v) := by
  have hd := (H.interior.smooth.contMDiffAt (openStrip_open.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have he : u ∘ H.pt =ᶠ[𝓝 z] g :=
    (openStrip_open.eventually_mem hz).mono fun w hw => (hg w hw).symm
  rw [fderivWithin_of_mem_nhds (strip_nhds hz),← he.fderiv_eq (𝕜 := ℝ),← mfderiv_eq_fderiv,
    mfderiv_comp _ hu hd]
  rfl

theorem chain_time (hz : z ∈ openStrip S) {u : times 0 S × M → ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) u (H.pt z)) {g : ℝ × X → ℝ}
    (hg : ∀ w ∈ openStrip S, g w = u (H.pt w)) :
    dtime S g z = H.n z * act H.optical.L u (H.pt z) := by
  have ht : mfderiv 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × E) H.pt z (1,0) =
      a.lapseValue (H.pt z) • H.optical.L (H.pt z) := H.interior.transported z hz
  rw [dtime,H.chain hz hu hg,ht,map_smul,H.lapse_pt hz]
  rfl

theorem chain_sect (hz : z ∈ openStrip S) {u : times 0 S × M → ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) u (H.pt z)) {g : ℝ × X → ℝ}
    (hg : ∀ w ∈ openStrip S, g w = u (H.pt w)) :
    dsect S g z = H.pull₁ (H.optical.screen.dP u) z := by
  ext v
  rw [H.pull₁_apply]
  exact (H.chain hz hu hg (0,v)).trans
    (H.optical.screen.dP_on u ⟨_,H.interior.mem hz v⟩).symm

private theorem at_pt (hz : z ∈ openStrip S) {u : times 0 S × M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) ∞ u (includeInterior ⁻¹' H.Ω)) :
    MDifferentiableAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) u (H.pt z) :=
  (hu.contMDiffAt (H.optical.isOpen.mem_nhds (H.pt_mem hz))).mdifferentiableAt (by simp)

/-! ### Scalars -/

/-- `d = δ - V log n` on the face. -/
theorem d_read : EqOn (H.read H.optical.d)
    (fun z => H.read H.optical.delta z - H.read H.optical.q z) (strip S) :=
  closed_eqOn H.time.1 (H.delta_smooth.sub H.q_smooth).continuousOn fun z hz => by
    rw [H.delta_inner hz,H.q_inner hz]
    rfl

/-- `ν = δ + V log n` on the face. -/
theorem nu_read : EqOn (H.read H.optical.nu)
    (fun z => H.read H.optical.delta z + H.read H.optical.q z) (strip S) :=
  closed_eqOn H.time.1 (H.delta_smooth.add H.q_smooth).continuousOn fun z hz => by
    rw [H.delta_inner hz,H.q_inner hz]
    rfl

theorem d_smooth : ContDiffOn ℝ ∞ (H.read H.optical.d) (strip S) :=
  (H.delta_smooth.sub H.q_smooth).congr H.d_read

theorem nu_smooth : ContDiffOn ℝ ∞ (H.read H.optical.nu) (strip S) :=
  (H.delta_smooth.add H.q_smooth).congr H.nu_read

theorem d_inner (hz : z ∈ openStrip S) : H.read H.optical.d z = H.optical.d (H.pt z) := by
  rw [H.d_read (openStrip_sub hz)]
  change H.read H.optical.delta z - H.read H.optical.q z = _
  rw [H.delta_inner hz,H.q_inner hz]
  rfl

theorem nu_inner (hz : z ∈ openStrip S) : H.read H.optical.nu z = H.optical.nu (H.pt z) := by
  rw [H.nu_read (openStrip_sub hz)]
  change H.read H.optical.delta z + H.read H.optical.q z = _
  rw [H.delta_inner hz,H.q_inner hz]
  rfl

/-- `Lb = -bd` on the face. -/
theorem Lb_read : EqOn (H.read (act H.optical.L H.optical.b))
    (fun z => -H.read H.optical.b z * H.read H.optical.d z) (strip S) :=
  closed_eqOn H.time.1 (H.b_smooth.neg.mul H.d_smooth).continuousOn fun z hz => by
    rw [H.optical.L_b (H.pt_mem hz),H.b_inner hz,H.d_inner hz]

/-- `q_b = Bb - bν` on the face. -/
theorem qb_read : EqOn (H.read H.optical.qb) (fun z => H.read (act H.optical.B H.optical.b) z -
    H.read H.optical.b z * H.read H.optical.nu z) (strip S) :=
  closed_eqOn H.time.1 (H.Bb_smooth.sub (H.b_smooth.mul H.nu_smooth)).continuousOn
    fun z hz => by
      rw [H.Bb_inner hz,H.b_inner hz,H.nu_inner hz]
      rfl

theorem qb_smooth : ContDiffOn ℝ ∞ (H.read H.optical.qb) (strip S) :=
  (H.Bb_smooth.sub (H.b_smooth.mul H.nu_smooth)).congr H.qb_read

theorem qb_inner (hz : z ∈ openStrip S) : H.read H.optical.qb z = H.optical.qb (H.pt z) := by
  rw [H.qb_read (openStrip_sub hz)]
  change H.read (act H.optical.B H.optical.b) z -
    H.read H.optical.b z * H.read H.optical.nu z = _
  rw [H.Bb_inner hz,H.b_inner hz,H.nu_inner hz]
  rfl

/-- The time derivative `∂_t b = -n b d` on the closed cylinder. -/
theorem b_time (hz : z ∈ strip S) : dtime S (H.read H.optical.b) z =
    -(H.n z * H.read H.optical.b z * H.read H.optical.d z) := by
  refine eqOn_strip H.time.1 (dtime_smooth H.time.1 H.b_smooth).continuousOn
    ((H.n_smooth.mul H.b_smooth).mul H.d_smooth).neg.continuousOn (fun w hw => ?_) hz
  change _ = -(H.n w * H.read H.optical.b w * H.read H.optical.d w)
  rw [H.chain_time hw (H.at_pt hw H.optical.phase.smooth_b) fun _ => H.b_inner,
    H.optical.L_b (H.pt_mem hw),H.b_inner hw,H.d_inner hw]
  ring

/-! ### Screen fields -/

private theorem log_n : ContDiffOn ℝ ∞ (fun z => Real.log (H.n z)) (strip S) :=
  H.n_smooth.log fun _ hz => (H.n_pos hz).ne'

private theorem log_b : ContDiffOn ℝ ∞ (fun z => Real.log (H.read H.optical.b z)) (strip S) :=
  H.b_smooth.log fun _ hz => (H.b_pos hz).ne'

private theorem v_pull (hz : z ∈ openStrip S) :
    H.pull₁ H.optical.v z = dsect S (fun z => Real.log (H.n z)) z :=
  (H.chain_sect hz ((Negative.smooth_log_lapse a).mdifferentiable (by simp) _) fun _ hw =>
    congrArg Real.log (H.lapse_pt hw).symm).symm

private theorem log_b_pull (hz : z ∈ openStrip S) :
    H.pull₁ (H.optical.screen.dP (Real.log ∘ H.optical.b)) z =
      dsect S (fun z => Real.log (H.read H.optical.b z)) z :=
  (H.chain_sect hz (H.at_pt hz H.optical.smooth_log_b) fun _ hw =>
    congrArg Real.log (H.b_inner hw)).symm

theorem pull₁_add (F G : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) (z : ℝ × X) :
    H.pull₁ (F + G) z = H.pull₁ F z + H.pull₁ G z := by
  ext v
  change oneFormEquiv _ (F (H.pt z) + G (H.pt z)) _ = _
  rw [map_add]
  rfl

theorem pull₁_sub (F G : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) (z : ℝ × X) :
    H.pull₁ (F - G) z = H.pull₁ F z - H.pull₁ G z := by
  ext v
  change oneFormEquiv _ (F (H.pt z) - G (H.pt z)) _ = _
  rw [map_sub]
  rfl

/-- `κ̄ = κ - d_P log n` on the face. -/
theorem kappaBar_read : EqOn (H.read₁ H.optical.kappaBar)
    (fun z => H.read₁ H.optical.kappa z - dsect S (fun z => Real.log (H.n z)) z) (strip S) :=
  closed_eqOn H.time.1 (H.kappa_smooth.sub (dsect_smooth H.time.1 H.log_n)).continuousOn
    fun z hz => by
      change H.pull₁ (H.optical.kappa - H.optical.v) z = H.read₁ H.optical.kappa z - _
      rw [H.pull₁_sub,H.v_pull hz,H.kappa_inner hz]

/-- `ζ = κ + d_P log b` on the face. -/
theorem zeta_read : EqOn (H.read₁ H.optical.zeta) (fun z => H.read₁ H.optical.kappa z +
    dsect S (fun z => Real.log (H.read H.optical.b z)) z) (strip S) :=
  closed_eqOn H.time.1 (H.kappa_smooth.add (dsect_smooth H.time.1 H.log_b)).continuousOn
    fun z hz => by
      change H.pull₁ (H.optical.kappa + H.optical.screen.dP (Real.log ∘ H.optical.b)) z =
        H.read₁ H.optical.kappa z + _
      rw [H.pull₁_add,H.log_b_pull hz,H.kappa_inner hz]

theorem kappaBar_smooth : ContDiffOn ℝ ∞ (H.read₁ H.optical.kappaBar) (strip S) :=
  (H.kappa_smooth.sub (dsect_smooth H.time.1 H.log_n)).congr H.kappaBar_read

theorem zeta_smooth : ContDiffOn ℝ ∞ (H.read₁ H.optical.zeta) (strip S) :=
  (H.kappa_smooth.add (dsect_smooth H.time.1 H.log_b)).congr H.zeta_read

theorem kappaBar_inner (hz : z ∈ openStrip S) :
    H.read₁ H.optical.kappaBar z = H.pull₁ H.optical.kappaBar z := by
  rw [H.kappaBar_read (openStrip_sub hz)]
  change H.read₁ H.optical.kappa z - _ = H.pull₁ (H.optical.kappa - H.optical.v) z
  rw [H.pull₁_sub,H.v_pull hz,H.kappa_inner hz]

theorem zeta_inner (hz : z ∈ openStrip S) :
    H.read₁ H.optical.zeta z = H.pull₁ H.optical.zeta z := by
  rw [H.zeta_read (openStrip_sub hz)]
  change H.read₁ H.optical.kappa z + _ =
    H.pull₁ (H.optical.kappa + H.optical.screen.dP (Real.log ∘ H.optical.b)) z
  rw [H.pull₁_add,H.log_b_pull hz,H.kappa_inner hz]

/-- `d_P b` is the derivative of `b` along the sections. -/
theorem dPb_read : EqOn (H.read₁ (H.optical.screen.dP H.optical.b))
    (dsect S (H.read H.optical.b)) (strip S) :=
  closed_eqOn H.time.1 (dsect_smooth H.time.1 H.b_smooth).continuousOn fun _ hz =>
    (H.chain_sect hz (H.at_pt hz H.optical.phase.smooth_b) fun _ => H.b_inner).symm

/-- `d_P b = b(ζ-κ)` on the face. -/
theorem dPb_eq : EqOn (H.read₁ (H.optical.screen.dP H.optical.b)) (fun z =>
    H.read H.optical.b z • (H.read₁ H.optical.zeta z - H.read₁ H.optical.kappa z)) (strip S) :=
  closed_eqOn H.time.1 (H.b_smooth.smul (H.zeta_smooth.sub H.kappa_smooth)).continuousOn
    fun z hz => by
      rw [H.zeta_inner hz,H.kappa_inner hz,H.b_inner hz]
      ext v
      rw [H.pull₁_apply,H.optical.dP_b (H.pt_mem hz),map_smul,map_sub]
      rfl

private theorem inv_n : ContDiffOn ℝ ∞ (fun z => (2 * H.n z)⁻¹) (strip S) :=
  (contDiffOn_const.mul H.n_smooth).inv fun _ hz => mul_ne_zero two_ne_zero (H.n_pos hz).ne'

private theorem chi_pull (hz : z ∈ openStrip S) :
    H.pull₂ H.optical.chi z = (2 * H.n z)⁻¹ • dtime S H.γ z := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) (H.pt z)
  ext v w
  have hd : HasFDerivAt H.γ (fderiv ℝ H.γ z) z :=
    (((H.gamma_smooth z (openStrip_sub hz)).contDiffAt (strip_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h₁ : HasLineDerivAt ℝ (fun y => H.γ y v w) (fderiv ℝ H.γ z (1,0) v w) z (1,0) := by
    have := ((hd.clm_apply (hasFDerivAt_const v z)).clm_apply
      (hasFDerivAt_const w z)).hasLineDerivAt (1,0)
    simpa using this
  have h₂ := H.interior.metric_derivative hz v w
  have he : (fun y => H.γ y v w) =ᶠ[𝓝 z] fun y => H.interior.γ y v w := by
    filter_upwards [openStrip_open.mem_nhds hz] with y hy
    rw [H.gamma_inner hy]
    rfl
  have h := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hl : a.lapseValue (inside H.time.1 z.1,H.x z) = H.n z := H.lapse_pt hz
  rw [H.interior.K_eq hz,hl] at h
  change H.pull₂ H.optical.chi z v w = (2 * H.n z)⁻¹ * dtime S H.γ z v w
  rw [H.pull₂_apply,dtime,fderivWithin_of_mem_nhds (strip_nhds hz),h]
  have := (H.n_pos (openStrip_sub hz)).ne'
  field_simp
  rfl

/-- `χ = (2n)⁻¹ ∂_t γ` on the face. -/
theorem chi_read : EqOn (H.read₂ H.optical.chi)
    (fun z => (2 * H.n z)⁻¹ • dtime S H.γ z) (strip S) :=
  closed_eqOn H.time.1 (H.inv_n.smul (dtime_smooth H.time.1 H.gamma_smooth)).continuousOn
    fun _ => H.chi_pull

theorem chi_smooth : ContDiffOn ℝ ∞ (H.read₂ H.optical.chi) (strip S) :=
  (H.inv_n.smul (dtime_smooth H.time.1 H.gamma_smooth)).congr H.chi_read

theorem chi_inner (hz : z ∈ openStrip S) :
    H.read₂ H.optical.chi z = H.pull₂ H.optical.chi z :=
  (H.chi_read (openStrip_sub hz)).trans (H.chi_pull hz).symm

/-- `χ̄ = -χ - 2k_P` on the face. -/
theorem chiBar_read : EqOn (H.read₂ H.optical.chiBar) (fun z =>
    -H.read₂ H.optical.chi z - (2:ℝ) • H.read₂ H.optical.kP z) (strip S) :=
  closed_eqOn H.time.1 (H.chi_smooth.neg.sub (H.kP_smooth.const_smul 2)).continuousOn
    fun z hz => by
      rw [H.chi_inner hz,H.kP_inner hz]
      ext v w
      exact H.optical.chiBar_eq (H.pt_mem hz) ⟨_,H.interior.mem hz v⟩ ⟨_,H.interior.mem hz w⟩

theorem chiBar_smooth : ContDiffOn ℝ ∞ (H.read₂ H.optical.chiBar) (strip S) :=
  (H.chi_smooth.neg.sub (H.kP_smooth.const_smul 2)).congr H.chiBar_read

theorem chiBar_inner (hz : z ∈ openStrip S) :
    H.read₂ H.optical.chiBar z = H.pull₂ H.optical.chiBar z := by
  rw [H.chiBar_read (openStrip_sub hz)]
  change -H.read₂ H.optical.chi z - (2:ℝ) • H.read₂ H.optical.kP z = _
  rw [H.chi_inner hz,H.kP_inner hz]
  ext v w
  exact (H.optical.chiBar_eq (H.pt_mem hz) ⟨_,H.interior.mem hz v⟩
    ⟨_,H.interior.mem hz w⟩).symm

/-! ### The evolution of `q_b` -/

/-- The vectors `Z_v` fill the screen. -/
theorem Z_surj (hz : z ∈ openStrip S) {x : TangentSpace 𝓘(ℝ,ℝ × E) (H.pt z)}
    (hx : x ∈ (H.optical.screen.fibre (H.pt z)).plane) : ∃ w, H.interior.Z z w = x := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) (H.pt z)
  let L : X →ₗ[ℝ] (H.optical.screen.fibre (H.pt z)).plane :=
    (H.interior.Z z).toLinearMap.codRestrict _ (H.interior.mem hz)
  have hi : Function.Injective L := fun _ _ h =>
    H.interior.injective hz (congrArg Subtype.val h)
  have hd : finrank ℝ X = finrank ℝ (H.optical.screen.fibre (H.pt z)).plane := by
    have h := (H.optical.screen.validAt (H.pt_mem hz)).finrank_plane
    have h4 : finrank ℝ (TangentSpace 𝓘(ℝ,ℝ × E) (H.pt z)) = 4 := H.optical.dimension_four
    rw [h,h4,finrank_euclideanSpace_fin]
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi ⟨x,hx⟩
  exact ⟨w,congrArg Subtype.val hw⟩

/-- The pairing of two covectors with the inverse of the section metric. -/
def dual (z : ℝ × X) (A B : X →L[ℝ] ℝ) : ℝ := A ((H.γ z).inverse B)

theorem pair_pull (hz : z ∈ openStrip S) (F G : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) :
    H.optical.screen.pair F G (H.pt z) = H.dual z (H.pull₁ F z) (H.pull₁ G z) := by
  have hp := H.pt_mem hz
  obtain ⟨w,hw⟩ := H.Z_surj hz (H.optical.screen.sharp_mem hp G)
  have hγ : H.γ z w = H.pull₁ G z := by
    ext v
    rw [γ,← H.gamma_inner hz]
    change a.metric (H.pt z) (H.interior.Z z w) (H.interior.Z z v) = _
    rw [hw]
    exact H.optical.screen.sharp_pair G ⟨_,H.interior.mem hz v⟩
  rw [H.optical.screen.pair_sharp hp,← hw,dual,← hγ,
    (H.gamma_invertible (openStrip_sub hz)).inverse_apply_self]
  rfl

/-- The quadratic remainder `F_b = -2nb ζ·(ζ+2κ̄)`. -/
def Fb (z : ℝ × X) : ℝ := -2 * H.n z * H.read H.optical.b z *
  H.dual z (H.read₁ H.optical.zeta z)
    (H.read₁ H.optical.zeta z + (2:ℝ) • H.read₁ H.optical.kappaBar z)

/-- The curvature component `nρ` on the face. -/
def rhoN : ℝ × X → ℝ := H.read fun p => a.lapseValue p * H.optical.rho p

theorem Fb_smooth : ContDiffOn ℝ ∞ H.Fb (strip S) :=
  ((contDiffOn_const.mul H.n_smooth).mul H.b_smooth).mul (H.zeta_smooth.clm_apply
    (H.inverse_smooth.clm_apply (H.zeta_smooth.add (H.kappaBar_smooth.const_smul 2))))

private theorem rho_pull (hz : z ∈ openStrip S) :
    a.lapseValue (H.pt z) * H.optical.rho (H.pt z) =
      (H.Fb z - dtime S (H.read H.optical.qb) z) / (2 * H.read H.optical.b z) := by
  have hb := (H.b_pos (openStrip_sub hz)).ne'
  have hs : H.pull₁ (H.optical.zeta + (2:ℝ) • H.optical.kappaBar) z =
      H.pull₁ H.optical.zeta z + (2:ℝ) • H.pull₁ H.optical.kappaBar z := by
    rw [H.pull₁_add]
    ext v
    change _ + oneFormEquiv _ ((2:ℝ) • H.optical.kappaBar (H.pt z)) _ = _
    rw [map_smul]
    rfl
  rw [H.chain_time hz (H.at_pt hz H.optical.smooth_qb) fun _ => H.qb_inner,
    H.optical.L_qb (H.pt_mem hz),H.pair_pull hz,hs,Fb,H.zeta_inner hz,H.kappaBar_inner hz,
    H.b_inner hz,H.lapse_pt hz]
  rw [H.b_inner hz] at hb
  field_simp
  ring

private theorem rho_formula : ContDiffOn ℝ ∞ (fun z =>
    (H.Fb z - dtime S (H.read H.optical.qb) z) / (2 * H.read H.optical.b z)) (strip S) :=
  (H.Fb_smooth.sub (dtime_smooth H.time.1 H.qb_smooth)).div (contDiffOn_const.mul H.b_smooth)
    fun _ hz => mul_ne_zero two_ne_zero (H.b_pos hz).ne'

theorem rho_read : EqOn H.rhoN (fun z =>
    (H.Fb z - dtime S (H.read H.optical.qb) z) / (2 * H.read H.optical.b z)) (strip S) :=
  closed_eqOn H.time.1 H.rho_formula.continuousOn fun _ => H.rho_pull

theorem rho_smooth : ContDiffOn ℝ ∞ H.rhoN (strip S) := H.rho_formula.congr H.rho_read

theorem rho_inner (hz : z ∈ openStrip S) :
    H.rhoN z = a.lapseValue (H.pt z) * H.optical.rho (H.pt z) :=
  (H.rho_read (openStrip_sub hz)).trans (H.rho_pull hz).symm

/-- The curvature component `ρ` itself on the closed cylinder. -/
theorem rho_div : EqOn (H.read H.optical.rho) (fun z => H.rhoN z / H.n z) (strip S) :=
  closed_eqOn H.time.1 (H.rho_smooth.div H.n_smooth fun _ hz => (H.n_pos hz).ne').continuousOn
    fun z hz => by
      rw [H.rho_inner hz,show a.lapseValue (H.pt z) = H.n z from H.lapse_pt hz,
        mul_div_cancel_left₀ _ (H.n_pos (openStrip_sub hz)).ne']

theorem curvature_smooth : ContDiffOn ℝ ∞ (H.read H.optical.rho) (strip S) :=
  (H.rho_smooth.div H.n_smooth fun _ hz => (H.n_pos hz).ne').congr H.rho_div

/-- `ξ = 2κ - κ̄ - ζ` on the closed cylinder. -/
theorem xi_read : EqOn (H.read₁ H.optical.xi) (fun z => (2:ℝ) • H.read₁ H.optical.kappa z -
    H.read₁ H.optical.kappaBar z - H.read₁ H.optical.zeta z) (strip S) :=
  closed_eqOn H.time.1 (((H.kappa_smooth.const_smul 2).sub H.kappaBar_smooth).sub
    H.zeta_smooth).continuousOn fun z hz => by
      rw [H.kappa_inner hz,H.kappaBar_inner hz,H.zeta_inner hz]
      change H.pull₁ (H.optical.kappa + H.optical.v - H.optical.zeta) z =
        (2:ℝ) • H.pull₁ H.optical.kappa z - H.pull₁ (H.optical.kappa - H.optical.v) z - _
      rw [H.pull₁_sub,H.pull₁_sub,H.pull₁_add,two_smul]
      abel

theorem xi_smooth : ContDiffOn ℝ ∞ (H.read₁ H.optical.xi) (strip S) :=
  (((H.kappa_smooth.const_smul 2).sub H.kappaBar_smooth).sub H.zeta_smooth).congr H.xi_read

/-- The transport equation `∂_t q_b = -2b(nρ) + F_b` on the closed cylinder. -/
theorem qb_time (hz : z ∈ strip S) : dtime S (H.read H.optical.qb) z =
    -2 * H.read H.optical.b z * H.rhoN z + H.Fb z := by
  have hb := (H.b_pos hz).ne'
  rw [H.rho_read hz]
  field_simp
  ring

end Curvature.Optical.FixedFace.Traces.Face
