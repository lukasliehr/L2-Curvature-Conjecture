import Curvature.Optical.Buffer.FaceSuprema
import Curvature.Optical.Buffer.Original
import Curvature.Optical.PhaseSlab.CapOperator
import Curvature.Optical.PhaseSlab.Slots
import Curvature.TransportCap.Cap

/-!
# The record of a prepared angular cap

Definition `st:fd115-2:notation`. The finite list of lapse powers, `r_*` and `d₀` are fixed before
the slab. A record is a prepared buffer with `0 < η`, actual cap size `a ≤ η`, an aperture
`0 < c_* ≤ c_F` and a frequency `Λ = 2^j`. The caps, regions, cutoffs, symbols, ray labels, measures
and mixed norms are functions of the record. Because of `c_* ≤ c_F ≤ 1/4` every cap is a cap of
Definition `st:angular:cap-def`. The norms on faces and sections are `BufferSlab.ownNorm` and
`BufferSlab.secNorm`, and the connection on section tensors is `PhaseSlab.covPS`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Metric (closedBall)
open NormalData (Ψ)
open PhaseSlab (SpectralCap sectionArea sliceVolume slabVolume face)

/-- The choices which precede the slab, a finite list of real powers with `0` and `-1`, and the
numbers `r_* ≥ 1` and `0 < d₀ ≤ 1/4`. -/
structure CapChoices where
  powers : Finset ℝ
  zero_mem : (0:ℝ) ∈ powers
  neg_one_mem : (-1:ℝ) ∈ powers
  r : ℝ
  one_le_r : 1 ≤ r
  d₀ : ℝ
  d₀_mem : d₀ ∈ Ioc (0:ℝ) (1/4)

/-- The enlarged list `𝓕' = 𝓕 ∪ (𝓕-1) ∪ (𝓕+1) ∪ {-2,-1,0}`. -/
def CapChoices.enlarged (F : CapChoices) : Finset ℝ :=
  F.powers ∪ F.powers.image (· - 1) ∪ F.powers.image (· + 1) ∪ {-2,-1,0}

theorem CapChoices.subset_enlarged (F : CapChoices) : F.powers ⊆ F.enlarged := fun a ha => by
  simp [enlarged,ha]

theorem CapChoices.mem_enlarged (F : CapChoices) {a : ℝ} (ha : a ∈ F.powers) :
    a - 1 ∈ F.enlarged ∧ a + 1 ∈ F.enlarged := by
  constructor <;> simp [enlarged,ha]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The largest aperture `c_F` of the buffer at `A = 2`. -/
def aperture (P : Preparation p₀) (I₀ : ℝ) : ℝ := BufferSlab.angleConst 2 P.par.Λ I₀ (3*P.R)

/-- The record of a prepared angular cap for the choices `P` and `F` on `[0,S]`, with chart size
`h`, smallness `η`, seed size `I₀`, aperture `c_*` and frequency `2^j`. -/
structure AngularCap (P : Preparation p₀) (F : CapChoices) (S h η I₀ cs : ℝ) (j : ℕ) extends
    PreparedBuffer P S h η I₀ where
  η_pos : 0 < η
  size_le : cap.d.η.toReal ≤ η
  cs_mem : cs ∈ Ioc 0 (aperture P I₀)

namespace AngularCap

variable {P : Preparation p₀} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    (D : AngularCap P F S h η I₀ cs j)

include D in
theorem aperture_mem : aperture P I₀ ∈ Ioc (0:ℝ) (1/4) :=
  ⟨D.input.constants_pos.2.1,min_le_left _ _⟩

/-! ### Caps, regions and the radial cutoff -/

/-- The spectral cap with the centre ν, the frequency `Λ = 2^j` and the aperture `c_*`. -/
def spectral (ν : Sphere) : SpectralCap where
  Λ := 2^j
  c := cs
  ν := ν
  one_le := one_le_pow₀ one_le_two
  pos := D.cs_mem.1
  le_half := by linarith [D.cs_mem.2,D.aperture_mem.2]

theorem spectral_spec (ν : Sphere) : (D.spectral ν).Λ = 2^j ∧
    (D.spectral ν).δ = cs * (2^j : ℝ) ^ (-(1:ℝ)/2) ∧ 0 < (D.spectral ν).δ ∧
    (D.spectral ν).δ ≤ cs ∧ cs ≤ aperture P I₀ ∧ aperture P I₀ ≤ 1/4 :=
  ⟨rfl,rfl,(D.spectral ν).δ_mem.1,mul_le_of_le_one_right D.cs_mem.1.le
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by norm_num)),D.cs_mem.2,
    D.aperture_mem.2⟩

theorem mem_cap {ν θ : Sphere} :
    θ ∈ (D.spectral ν).cap ↔ ‖θ.val - ν.val‖ ≤ (D.spectral ν).δ := Iff.rfl

/-- The region `K = [0,S] × {|x| ≤ 3R_*}`. -/
def inner (_ : AngularCap P F S h η I₀ cs j) : Set (ℝ × Space) := Icc 0 S ×ˢ closedBall 0 (3*P.R)

/-- The region `K₂ = [0,S] × {|x| ≤ r₂}`. -/
def outer (_ : AngularCap P F S h η I₀ cs j) : Set (ℝ × Space) :=
  Icc 0 S ×ˢ closedBall 0 (radiusTwo 2 P.par.Λ P.R)

theorem inner_subset : D.inner ⊆ D.outer := by
  obtain ⟨-,h1,h2,-⟩ := D.input.radii_order
  exact prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by linarith))

/-- The cutoff `ψ = χ_{5R_*/2,3R_*}` has values in `[0,1]`, is one near the support of ι and is
supported in K. -/
theorem outputCut_spec : ContDiff ℝ ∞ (outputCut P.R) ∧ (∀ x, outputCut P.R x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ tsupport P.ι, outputCut P.R =ᶠ[𝓝 x] 1) ∧
    (tsupport fun p : ℝ × Space => outputCut P.R p.2) ∩ Icc 0 S ×ˢ univ ⊆ D.inner := by
  obtain ⟨-,-,h1,h2,h3,h4⟩ := D.input.output_cutoffs
  exact ⟨h1,h2,h3,h4⟩

/-! ### Symbols -/

/-- The weight `e_p = η 64^{-p}`. -/
def weight (_ : AngularCap P F S h η I₀ cs j) (q : ℕ) : ℝ := η / 64^q

theorem weight_pos (q : ℕ) : 0 < D.weight q := div_pos D.η_pos (by positivity)

/-- The defect `β = b - 1`. -/
def β (p : ℝ × Space) (θ : Sphere) : ℝ := D.b p θ - 1

/-- The symbol `f_p = ιτβ^p`, with `β⁰ = 1`. -/
def f (q : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  P.ι p.2 * PhaseSlab.tau D.phase p θ * D.β p θ ^ q

/-- The symbol `G_a = b^a f_p`. -/
def Ga (a : ℝ) (q : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ := D.b p θ ^ a * D.f q p θ

/-- The increment `w_ω = Λ^{1/2}(N_ω - N_ν)`. -/
def w (ν : Sphere) (p : ℝ × Space) (θ : Sphere) : Space := √(2^j) • (D.N p θ - D.N p ν)

theorem symbols_zero (p : ℝ × Space) (θ : Sphere) :
    D.f 0 p θ = P.ι p.2 * PhaseSlab.tau D.phase p θ ∧ D.Ga 0 0 p θ = D.f 0 p θ := by
  simp [f,Ga]

/-- The components of a slice vector in the frame `(E_i)`. -/
def components (p : ℝ × Space) (v : Space) : Space :=
  WithLp.toLp 2 fun i => D.slab.slice p v (D.frame.E i p)

/-- The components of the tensor `U w^{⊗k}` in the frame `(E_i)`, with `w^{⊗0} = 1`. -/
def tensor (ν : Sphere) (k : ℕ) (U : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) :
    PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  TransportCap.power k (D.components p (D.w ν p θ)) (U p θ : ℂ)

/-! ### Cap integrals -/

/-- The cap integral `A_a h` at the centre ν of an amplitude in a fixed fibre. -/
def op {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (ν : Sphere)
    (a : ℝ × Space → Sphere → V) (h : (D.spectral ν).data) (p : ℝ × Space) : V :=
  (D.spectral ν).operator (fun θ => D.u (p.1,p.2,θ)) (a p) h

/-! ### Rays and mixed norms -/

/-- The labels `(v,x₀)` of the centre rays, `u(0,x₀,ν) = v`. -/
def rays (ν : Sphere) : Set (ℝ × Space) := {z | D.u (0,z.2,ν) = z.1}

/-- The measure `dz = dv dA_{0,v,ν}(x₀)` on the labels of the centre rays. -/
def rayMeasure (ν : Sphere) : Measure (ℝ × Space) :=
  ((sliceVolume D.slab 0).withDensity fun x => ENNReal.ofReal (D.b (0,x) ν)⁻¹).map
    fun x => (D.u (0,x,ν),x)

/-- The point at time t on the integral curve of `nL_ν` through `(0,x₀)`. -/
def rayPoint (ν : Sphere) (x₀ : Space) (t : ℝ) : ℝ × Space := (t,D.X ν (t,Ψ D.u 0 ν x₀))

/-- The norm `L^q_z L^r_t` along the centre rays. -/
def mixed {V : Type*} [NormedAddCommGroup V] (ν : Sphere) (q r : ℝ≥0∞) (H : ℝ × Space → V) :
    ℝ≥0∞ :=
  eLpNorm (fun z : ℝ × Space =>
    eLpNorm (fun t => H (D.rayPoint ν z.2 t)) r (volume.restrict (Icc 0 S))) q (D.rayMeasure ν)

/-- The norm `L^q_y L^r_t` on the face `{u_ω = v}` in the optical labels `y = d_ωu`, taken in round
orthonormal coordinates. -/
def planar {V : Type*} [NormedAddCommGroup V] {θ : Sphere} (a : NormalizedPhase.AngularBasis θ)
    (v : ℝ) (q r : ℝ≥0∞) (H : ℝ × Space → V) : ℝ≥0∞ :=
  eLpNorm (fun y : EuclideanSpace ℝ (Fin 2) =>
    eLpNorm (fun t => H (t,D.chart a (t,(v,y)))) r (volume.restrict (Icc 0 S))) q volume

/-- The norm `Q(H) = ‖H‖_{L^∞_y L²_t}` in the angular optical chart. -/
def Q {V : Type*} [NormedAddCommGroup V] {θ : Sphere} (a : NormalizedPhase.AngularBasis θ)
    (v : ℝ) (H : ℝ × Space → V) : ℝ≥0∞ := D.planar a v ⊤ 2 H

/-- The length of the differential `d_P f` of a function on the slice in the directions of the
section, `|Π∇f|`. -/
def slope (t : ℝ) (θ : Sphere) (f : Space → ℝ) (x : Space) : ℝ :=
  D.slab.length (t,x) (D.slab.grad (t,x) (fun q => f q.2) -
    D.slab.slice (t,x) (D.N (t,x) θ) (D.slab.grad (t,x) fun q => f q.2) • D.N (t,x) θ)

/-- The scalar `H¹` norm on a section, `(‖f‖₂² + ‖d_P f‖₂²)^{1/2}` in area. -/
def sectionH (t v : ℝ) (θ : Sphere) (f : Space → ℝ) : ℝ≥0∞ :=
  (eLpNorm f 2 (sectionArea D.phase t v θ) ^ 2 +
    eLpNorm (D.slope t θ f) 2 (sectionArea D.phase t v θ) ^ 2) ^ (1/2 : ℝ)

/-- The scalar `H^{-1}` norm on a section, the dual of the `H¹` norm for the area pairing. -/
def sectionDual (t v : ℝ) (θ : Sphere) (f : Space → ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : Space → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ D.sectionH t v θ φ ≤ 1},
    ‖∫ x, f x * φ.val x ∂sectionArea D.phase t v θ‖ₑ

/-! ### Properties -/

section Pointwise

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- The square sum of the components in the frame is the length of a slice vector. -/
theorem components_norm (v : Space) : ‖D.components p v‖ = D.slab.length p v := by
  obtain ⟨b,hb,ho⟩ := D.frame.exists_basis_at hp
  rw [EuclideanSpace.norm_eq,NormalSlab.length]
  congr 1
  refine Eq.trans ?_ (ho.squared v).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,← ho.coord v i,hb i]
  rfl

/-- The Hilbert length of `U w^{⊗k}` is `|w|^k |U|`, and the tensor is U for `k = 0`. -/
theorem tensor_norm (ν : Sphere) (k : ℕ) (U : ℝ × Space → Sphere → ℝ) (θ : Sphere) :
    ‖D.tensor ν k U p θ‖ = D.slab.length p (D.w ν p θ) ^ k * |U p θ| := by
  rw [tensor,TransportCap.power_norm,D.components_norm hp,Complex.norm_real,Real.norm_eq_abs]

end Pointwise

/-- The measure dz is the iterated integral over the levels and the initial sections. -/
theorem lintegral_rayMeasure (ν : Sphere) {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂D.rayMeasure ν = ∫⁻ v, ∫⁻ x, H (v,x) ∂sectionArea D.phase 0 v ν := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  have hu : Measurable fun x : Space => D.u (0,x,ν) :=
    (PhaseSlab.slice_smooth D.phase (mem_univ ν) h0).continuous.measurable
  have hb : Measurable fun x : Space => ENNReal.ofReal (D.b (0,x) ν)⁻¹ := by
    have h1 : Continuous fun x : Space => D.b (0,x) ν :=
      (PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab PhaseSlab.joint_b
        (mem_univ ν))).comp_continuous (continuous_const.prodMk continuous_id)
          fun x => ⟨h0,mem_univ x⟩
    exact (h1.inv₀ fun x =>
      (D.phase.b_pos (p := (0,x)) h0 (mem_univ ν)).ne').measurable.ennreal_ofReal
  have hm : Measurable fun x : Space => H (D.u (0,x,ν),x) := hH.comp (hu.prodMk measurable_id')
  rw [rayMeasure,lintegral_map hH (hu.prodMk measurable_id'),
    lintegral_withDensity_eq_lintegral_mul _ hb hm,
    PhaseSlab.coarea_slice D.phase h0 (mem_univ ν) (hb.mul hm)]
  refine lintegral_congr fun v => lintegral_congr_ae ?_
  have hs : ∀ᵐ x ∂sectionArea D.phase 0 v ν, x ∈ PhaseSlab.cut D.phase 0 v ν :=
    PhaseSlab.sectionArea_compl D.phase 0 v ν
  filter_upwards [hs] with x hx
  have h1 : D.u (0,x,ν) = v := hx
  have h2 : 0 < D.b (0,x) ν := D.phase.b_pos (p := (0,x)) h0 (mem_univ ν)
  rw [Pi.mul_apply,h1,mul_right_comm,← ENNReal.ofReal_mul (inv_pos.mpr h2).le,
    inv_mul_cancel₀ h2.ne',ENNReal.ofReal_one,one_mul]

/-- The measure dz is carried by the labels of the centre rays. -/
theorem rayMeasure_compl (ν : Sphere) : D.rayMeasure ν (D.rays ν)ᶜ = 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  have hu : Continuous fun x : Space => D.u (0,x,ν) :=
    (PhaseSlab.slice_smooth D.phase (mem_univ ν) h0).continuous
  have hm : MeasurableSet (D.rays ν) :=
    (isClosed_eq (hu.comp continuous_snd) continuous_fst).measurableSet
  rw [rayMeasure,Measure.map_apply (hu.measurable.prodMk measurable_id') hm.compl]
  refine measure_mono_null (t := ∅) (fun x hx => hx ?_) measure_empty
  exact (rfl : D.u (0,x,ν) = D.u (0,x,ν))

/-- The rays start at `(0,x₀)`, keep their optical labels and are integral curves of `nL_ν`. -/
theorem rayPoint_spec (ν : Sphere) (x₀ : Space) : D.rayPoint ν x₀ 0 = (0,x₀) ∧
    (∀ t ∈ Icc 0 S, Ψ D.u t ν (D.rayPoint ν x₀ t).2 = Ψ D.u 0 ν x₀) ∧
    ∀ t ∈ Icc 0 S, HasDerivWithinAt (D.rayPoint ν x₀)
      (D.slab.n (D.rayPoint ν x₀ t) • D.phase.L (D.rayPoint ν x₀ t) ν) (Icc 0 S) t := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.pos.le
  refine ⟨Prod.ext rfl (D.charts.left ν h0 x₀),fun t ht => D.charts.right ν ht _,fun t ht => ?_⟩
  have h1 := (hasDerivWithinAt_id t (Icc 0 S)).prodMk (D.charts.X_deriv ν ht (Ψ D.u 0 ν x₀))
  refine h1.congr_deriv ?_
  have hn := (D.slab.positive (D.rayPoint ν x₀ t).1 ht (D.rayPoint ν x₀ t).2).ne'
  have hL : D.phase.L (D.rayPoint ν x₀ t) ν =
      ((D.slab.n (D.rayPoint ν x₀ t))⁻¹,D.N (D.rayPoint ν x₀ t) ν) :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hL]
  exact Prod.ext (mul_inv_cancel₀ hn).symm rfl

/-! ### Smoothness of the symbols -/

/-- A smooth function of the label is jointly smooth in the point and the angle. -/
theorem joint_label {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    D.phase.JointFunction fun p _ => g p.2 := fun χ hχ ψ hψ => by
  have h1 : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact (hg.comp_contDiffOn h1).comp (contDiff_snd.comp contDiff_fst).contDiffOn
    fun q hq => hq.1.2.2

/-- The symbols `f_p` and `G_a` are smooth in the point and the angle, up to the caps. -/
theorem joint_symbols (a : ℝ) (q : ℕ) :
    D.phase.JointFunction (D.f q) ∧ D.phase.JointFunction (D.Ga a q) := by
  have hf : D.phase.JointFunction (D.f q) := fun χ hχ ψ hψ =>
    ((D.joint_label P.ι_spec.1 χ hχ ψ hψ).mul (PhaseSlab.joint_tau D.phase χ hχ ψ hψ)).mul
      (((PhaseSlab.joint_b χ hχ ψ hψ).sub contDiffOn_const).pow q)
  refine ⟨hf,fun χ hχ ψ hψ => ?_⟩
  refine ((PhaseSlab.joint_b χ hχ ψ hψ).rpow_const_of_ne fun z hz => ?_).mul (hf χ hχ ψ hψ)
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := D.phase.of_chart hz
  rw [PositivePhase.functionIn,PositivePhase.base_coords hx,ψ.left_inv hθ.1]
  exact (D.phase.b_pos hp hθ.2).ne'

section Bounded

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- At a fixed point of the slab the increment `w` is smooth in the angle. -/
theorem w_smooth (ν : Sphere) : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (D.w ν p) := fun θ =>
  ContMDiffAt.smul (f := fun _ : Sphere => (√(2^j) : ℝ)) (g := fun θ => D.N p θ - D.N p ν)
    (contMDiffAt_const (I' := 𝓘(ℝ,ℝ)))
    ((PhaseSlab.normal_smooth D.phase hp (mem_univ θ)).sub contMDiffAt_const)

/-- At a fixed point every tensor symbol `U w^{⊗k}` with U continuous in the angle is bounded. -/
theorem tensor_bounded (ν : Sphere) (k : ℕ) {U : ℝ × Space → Sphere → ℝ}
    (hU : Continuous (U p)) : ∃ C, ∀ θ, ‖D.tensor ν k U p θ‖ ≤ C := by
  have hw := (D.w_smooth hp ν).continuous
  have h1 : Continuous fun θ => D.slab.length p (D.w ν p θ) ^ k * |U p θ| :=
    ((Real.continuous_sqrt.comp (((D.slab.slice p).continuous.comp hw).clm_apply hw)).pow k).mul
      hU.abs
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  exact ⟨C,fun θ => (D.tensor_norm hp ν k U θ).trans_le ((le_abs_self _).trans
    (hC θ (mem_univ θ)))⟩

omit hp in
/-- The components of `U w^{⊗k}` are polynomials in the components of w. -/
theorem tensor_polynomial (k : ℕ) : ContDiff ℝ ∞ fun q : ℝ × Space =>
    TransportCap.power k (D.components p q.2) ((q.1 : ℝ) : ℂ) := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 (i : Fin k → Fin 3) : ContDiff ℝ ∞ fun q : ℝ × Space =>
      ∏ m, D.slab.slice p q.2 (D.frame.E (i m) p) := by
    refine contDiff_prod fun m _ => ?_
    have h3 : ContDiff ℝ ∞ fun v : Space => D.slab.slice p v (D.frame.E (i m) p) :=
      ((D.slab.slice p).flip (D.frame.E (i m) p)).contDiff
    exact h3.comp contDiff_snd
  refine (contDiff_piLp 2).mpr fun i => ?_
  exact (hc.comp (h2 i)).mul (hc.comp contDiff_fst)

/-- At a fixed point the tensor symbol `U w^{⊗k}` is smooth in the angle if U is. -/
theorem tensor_smooth (ν : Sphere) (k : ℕ) {U : ℝ × Space → Sphere → ℝ}
    (hU : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (U p)) :
    ContMDiff (𝓡 2) 𝓘(ℝ,PiLp 2 fun _ : Fin k → Fin 3 => ℂ) ∞ (D.tensor ν k U p) := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ × Space) ∞ fun θ => (U p θ,D.w ν p θ) :=
    hU.prodMk_space (D.w_smooth hp ν)
  have h2 : ContMDiff 𝓘(ℝ,ℝ × Space) 𝓘(ℝ,PiLp 2 fun _ : Fin k → Fin 3 => ℂ) ∞
      fun q : ℝ × Space => TransportCap.power k (D.components p q.2) ((q.1 : ℝ) : ℂ) :=
    (D.tensor_polynomial (p := p) k).contMDiff
  have he : D.tensor ν k U p =
      (fun q : ℝ × Space => TransportCap.power k (D.components p q.2) ((q.1 : ℝ) : ℂ)) ∘
        fun θ => (U p θ,D.w ν p θ) := rfl
  rw [he]
  exact h2.comp h1

/-- The symbols `f_p`, `G_a` and `b⁻¹` are continuous in the angle at a fixed point. -/
theorem symbols_continuous (a : ℝ) (q : ℕ) : Continuous (D.f q p) ∧ Continuous (D.Ga a q p) ∧
    Continuous (fun θ => (D.b p θ)⁻¹) := by
  have h (f : ℝ × Space → Sphere → ℝ) (hf : D.phase.JointFunction f) : Continuous (f p) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (PhaseSlab.joint_angle hf hp (mem_univ θ)).continuousAt
  exact ⟨h _ (D.joint_symbols a q).1,h _ (D.joint_symbols a q).2,
    (h _ PhaseSlab.joint_b).inv₀ fun θ => (D.phase.b_pos hp (mem_univ θ)).ne'⟩

end Bounded

/-! ### The phase and its coefficients -/

section Phase

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)
include hp

/-- The phase satisfies `grad u = -b⁻¹L`, `𝐠⁻¹(du,du) = 0` and `Tu = |∇u| = b⁻¹ > 0`. -/
theorem phase_equation :
    (D.slab.metric p).inverse (diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p) =
        -((D.b p θ)⁻¹ • D.phase.L p θ) ∧
      diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p ((D.slab.metric p).inverse
        (diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p)) = 0 ∧
      D.slab.rate p (D.phase.phase θ) = (D.b p θ)⁻¹ ∧
      D.slab.length p (D.phase.gradU p θ) = (D.b p θ)⁻¹ ∧ 0 < (D.b p θ)⁻¹ := by
  obtain ⟨h1,h2⟩ := PhaseSlab.gradient_null D.phase hp (mem_univ θ)
  refine ⟨h1,h2,(inv_inv _).symm,?_,inv_pos.mpr (D.phase.b_pos hp (mem_univ θ))⟩
  exact (inv_eq_iff_eq_inv.mpr (PhaseSlab.lapse_eq (P := D.phase) hp (mem_univ θ))).symm

/-- On the screen `χ(X,Y) = g(∇_X N,Y) - k(X,Y)`, and the torsion of the phase is
`ζ(X) = ½𝐠(𝐃_{L̲}L,X) = k(N,X) + X(log b)`. It comes from
`𝐃_{L̲}L = (k(N,N) + N log n)L + 2ζ^♯`. -/
theorem torsion {X Y : ℝ × Space} (hX : X ∈ PhaseSlab.screen D.phase p θ)
    (hY : Y ∈ PhaseSlab.screen D.phase p θ) :
    (D.phase.jet p θ).chi X Y =
        D.slab.slice p (PhaseSlab.covE D.slab p (fun q => D.N q θ) X) Y.2 - D.slab.k p X.2 Y.2 ∧
      (D.phase.jet p θ).zeta X =
        1/2 * D.slab.metric p (D.slab.cov p (fun q => D.phase.L q θ) (D.phase.B p θ)) X ∧
      (D.phase.jet p θ).zeta X = D.slab.k p X.2 (D.N p θ) +
        diff (Time.Domain.closedInterval D.pos) (D.phase.logb θ) p X ∧
      D.slab.cov p (fun q => D.phase.L q θ) (D.phase.B p θ) =
        (D.phase.jet p θ).nu • D.phase.L p θ +
          (2:ℝ) • D.slab.sharp p (D.phase.jet p θ).zeta := by
  obtain ⟨-,-,h1,-,-,-,h2,h3,-,-,h4,h5⟩ :=
    PhaseSlab.coefficients D.phase hp (mem_univ θ) hX hY
  refine ⟨?_,h1,?_,(D.phase.laws hp (mem_univ θ)).incoming⟩
  · rw [← h5,← h3,h4]
    ring
  · rw [Jet.zeta_apply,h2]
    refine congrArg (D.slab.k p X.2 (D.N p θ) + ·) ?_
    exact congrArg (diff (Time.Domain.closedInterval D.pos) (D.phase.logb θ) p)
      (PhaseSlab.proj_of_mem D.phase hX)

omit hp in
/-- The trace-free part `χ̂ = χ - τ g(Π·,Π·)/2`. -/
theorem chiHat_apply (X Y : ℝ × Space) : PhaseSlab.chiHat D.phase p θ X Y =
    (D.phase.jet p θ).chi X Y - PhaseSlab.tau D.phase p θ / 2 *
      D.slab.metric p (D.phase.proj p θ X) (D.phase.proj p θ Y) := rfl

end Phase

end AngularCap
end Curvature.Optical.Buffer
