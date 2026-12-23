import Curvature.AngularCutoff.Sector
import Curvature.Optical.Buffer.AngularCap
import Curvature.Optical.Buffer.Freezing

/-!
# Chordal caps and target coordinates

Definition `st:fm117-2:cap`. The target angle ω lies in the chordal cap of radius `δ ≤ c_F` about ν,
the arc Γ runs from ω to ν, and the second axis at ω is its initial velocity. The norms on the
faces use the metric length of a spatial covector, the length of its restriction to the section and
the round length. All these lengths are Borel, so the squared norms are iterated integrals.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label)
open PhaseSlab (sectionArea face projN)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem dual_continuous : Continuous fun z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) =>
    √(z.2 (z.1 z.2)) := by
  have h1 : Continuous fun z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) => z.1 z.2 :=
    continuous_fst.clm_apply continuous_snd
  have h2 : Continuous fun z : ((V →L[ℝ] ℝ) →L[ℝ] V) × (V →L[ℝ] ℝ) => z.2 (z.1 z.2) :=
    continuous_snd.clm_apply h1
  exact Real.continuous_sqrt.comp h2

private theorem projection_continuous [FiniteDimensional ℝ V] :
    Continuous fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V =>
      ContinuousLinearMap.id ℝ V - (z.1.flip z.2).smulRight z.2 := by
  refine continuous_const.sub (continuous_clm_apply.mpr fun v => ?_)
  exact ((continuous_fst.clm_apply continuous_const).clm_apply continuous_snd).smul continuous_snd

private theorem comp_continuous : Continuous fun z : (V →L[ℝ] ℝ) × (V →L[ℝ] V) => z.1.comp z.2 :=
  continuous_fst.clm_comp continuous_snd

end Vector

/-! ### The arc and the target basis -/

open Classical in
/-- The unit speed short arc Γ from ω to ν. For equal angles it is constant. -/
def targetArc (θ ν : Sphere) (r : ℝ) : Sphere := if h : ShortPair θ ν then h.arc r else θ

theorem targetArc_eq {θ ν : Sphere} (h : ShortPair θ ν) : targetArc θ ν = h.arc :=
  funext fun _ => dif_pos h

theorem targetArc_self (θ : Sphere) : targetArc θ θ = fun _ => θ :=
  funext fun _ => dif_neg fun h => absurd h.pos (by simp)

/-- The orthonormal bases at ω of the target coordinates. The second axis is `Γ̇(0)` for `ω ≠ ν`,
and every basis is allowed for equal angles. -/
def TargetBasis {θ : Sphere} (ν : Sphere) (a : AngularBasis θ) : Prop :=
  θ ≠ ν → (a 1).val = deriv (fun r => (targetArc θ ν r).val) 0

theorem targetBasis_iff {θ ν : Sphere} (h : ShortPair θ ν) (a : AngularBasis θ) :
    TargetBasis ν a ↔ (a 1).val = arcDir θ ν := by
  have h1 : deriv (fun r => (targetArc θ ν r).val) 0 = arcDir θ ν := by
    rw [targetArc_eq h,(h.arc_deriv 0).deriv,ShortPair.tangent]
    simp
  have h2 : θ ≠ ν := fun h3 => absurd h.pos (by simp [h3])
  rw [TargetBasis,h1]
  exact ⟨fun h3 => h3 h2,fun h3 _ => h3⟩

theorem exists_targetBasis {θ ν : Sphere} (h : θ ≠ ν → ShortPair θ ν) :
    ∃ a : AngularBasis θ, TargetBasis ν a := by
  rcases eq_or_ne θ ν with h1 | h1
  · exact ⟨PhaseSlab.planeBasis θ,fun h2 => absurd h1 h2⟩
  have h2 : ∃ a : AngularBasis ((h h1).arc 0), (a 1).val = arcDir θ ν := by
    refine ⟨((h h1).basis 0).reindex (Equiv.swap 0 1),?_⟩
    rw [OrthonormalBasis.reindex_apply,Equiv.symm_swap,Equiv.swap_apply_right,
      ShortPair.basis_apply]
    simp [ShortPair.frameVec,ShortPair.tangent]
  rw [(h h1).arc_zero] at h2
  obtain ⟨a,ha⟩ := h2
  exact ⟨a,(targetBasis_iff (h h1) a).mpr ha⟩

/-! ### The cap -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The target angle ω lies in the cap `B_ν(δ)` with `0 < δ ≤ c_F`, where `c_F` is the largest
aperture of the buffer geometry with `A = 2`. -/
structure TargetCap (P : Preparation p₀) (I₀ δ : ℝ) (ν θ : Sphere) : Prop where
  pos : 0 < δ
  le : δ ≤ aperture P I₀
  mem : θ ∈ AngularCutoff.Sector.cap ν δ

variable {P : Preparation p₀} {S h η I₀ δ : ℝ} {ν θ : Sphere}

/-- The arc from ω to ν in a cap. Its length is `ℓ ≤ πδ/2 < 1/2`, and the chord to its initial point
is comparable to the arc length. -/
theorem PreparedBuffer.cap_arc (D : PreparedBuffer P S h η I₀) (T : TargetCap P I₀ δ ν θ) :
    aperture P I₀ ∈ Ioc (0:ℝ) (1/4) ∧ (θ ≠ ν → ShortPair θ ν) ∧
    (targetArc θ ν 0 = θ ∧ targetArc θ ν (roundAngle θ ν) = ν) ∧
    (θ ≠ ν → 0 < roundAngle θ ν ∧ ∀ r, ‖deriv (fun s => (targetArc θ ν s).val) r‖ = 1) ∧
    (θ = ν → roundAngle θ ν = 0) ∧
    (roundAngle θ ν ≤ Real.pi/2 * δ ∧ Real.pi/2 * δ < 1/2) ∧
    ∀ r ∈ Icc 0 (roundAngle θ ν), r/2 ≤ ‖(targetArc θ ν r).val - θ.val‖ ∧
      ‖(targetArc θ ν r).val - θ.val‖ ≤ r := by
  have hc : aperture P I₀ ∈ Ioc (0:ℝ) (1/4) := ⟨D.input.constants_pos.2.1,min_le_left _ _⟩
  have hs : θ ≠ ν → ShortPair θ ν := fun h0 => D.input.shortPair h0 (T.mem.trans T.le)
  have h1 : Real.pi/2 * δ < 1/2 := by nlinarith [Real.pi_lt_d2,Real.pi_pos,T.pos,T.le,hc.2]
  have h0 : θ = ν → roundAngle θ ν = 0 := fun h2 => by
    rw [h2,roundAngle,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,Real.arccos_one]
  rcases eq_or_ne θ ν with h2 | h2
  · subst h2
    rw [targetArc_self,h0 rfl]
    refine ⟨hc,hs,⟨rfl,rfl⟩,fun h3 => absurd rfl h3,fun _ => rfl,
      ⟨mul_nonneg (by positivity) T.pos.le,h1⟩,fun r hr => ?_⟩
    rw [le_antisymm hr.2 hr.1]
    simp
  · have H := hs h2
    rw [targetArc_eq H]
    refine ⟨hc,hs,⟨H.arc_zero,H.arc_end⟩,fun _ => ⟨H.angle.1,fun r => (H.short_arc.2.2.1 r).2⟩,
      fun h3 => absurd h3 h2,⟨?_,h1⟩,fun r hr => ?_⟩
    · obtain ⟨-,h3,-⟩ := H.short_subarc (left_mem_Icc.mpr H.angle.1.le)
        (right_mem_Icc.mpr H.angle.1.le)
      rw [H.arc_zero,H.arc_end,zero_sub,abs_neg,abs_of_pos H.angle.1] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left T.mem (by positivity))
    · obtain ⟨-,h3,-⟩ := H.short_subarc hr (left_mem_Icc.mpr H.angle.1.le)
      have h4 : |r - 0| ≤ Real.pi := by
        rw [sub_zero,abs_of_nonneg hr.1]
        linarith [hr.2,H.angle.2,Real.pi_pos]
      have h5 := H.arc_chord h4
      rw [H.arc_zero,sub_zero,abs_of_nonneg hr.1] at h3 h5
      refine ⟨?_,?_⟩
      · nlinarith [Real.pi_lt_d2,norm_nonneg ((H.arc r).val - θ.val)]
      · rw [h5]
        linarith [Real.sin_le (x := r/2) (by linarith [hr.1])]

/-! ### The target chart -/

namespace BufferSlab

variable {Λ : ℝ} (B : BufferSlab S Λ) {α : Sphere} (a : AngularBasis α)

/-- The target chart `X_t(p,y,z) = Ψ_{t,ω}⁻¹(p,y,z)`, with `p = u_ω` and the components y, z of
`d_ωu` in the target basis. -/
def targetChart (t p y z : ℝ) : Space := B.chart a (t,(p,!₂[y,z]))

theorem targetChart_spec {A : ℝ} (hB : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (∀ p y z, Ψ B.u t α (B.targetChart a t p y z) = label a (p,!₂[y,z]) ∧
      B.u (t,B.targetChart a t p y z,α) = p ∧
      angularD (fun θ => B.u (t,B.targetChart a t p y z,θ)) α (a 0) = y ∧
      angularD (fun θ => B.u (t,B.targetChart a t p y z,θ)) α (a 1) = z) ∧
    ∀ x, B.targetChart a t (B.u (t,x,α)) (angularD (fun θ => B.u (t,x,θ)) α (a 0))
      (angularD (fun θ => B.u (t,x,θ)) α (a 1)) = x := by
  refine ⟨fun p y z => ⟨hB.right α ht _,hB.u_chart a ht _,?_,?_⟩,fun x => ?_⟩
  · rw [← B.planar_apply a (t,_) 0,targetChart,hB.planar_chart ht a]
    rfl
  · rw [← B.planar_apply a (t,_) 1,targetChart,hB.planar_chart ht a]
    rfl
  · conv_rhs => rw [← hB.chart_planar ht a x]
    refine congrArg (fun w => B.chart a (t,(B.u (t,x,α),w))) ?_
    ext i
    fin_cases i
    exacts [(B.planar_apply a (t,x) 0).symm,(B.planar_apply a (t,x) 1).symm]

/-! ### Lengths of covectors -/

/-- The length `|φ|` of a covector of the slice for the metric `g_t`. -/
def coLength (p : ℝ × Space) (φ : Space →L[ℝ] ℝ) : ℝ :=
  B.slab.length p ((B.slab.slice p).inverse φ)

/-- The length of the restriction of a covector to the tangent plane of the section, for the induced
metric. -/
def tanLength (p : ℝ × Space) (α : Sphere) (φ : Space →L[ℝ] ℝ) : ℝ :=
  B.coLength p (φ.comp (projN B.phase p α))

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)

theorem coLength_nonneg (φ : Space →L[ℝ] ℝ) : 0 ≤ B.coLength p φ := length_nonneg _ _ _

theorem tanLength_nonneg (φ : Space →L[ℝ] ℝ) : 0 ≤ B.tanLength p α φ := length_nonneg _ _ _

include hp

theorem dual_pair (φ : Space →L[ℝ] ℝ) (v : Space) :
    B.slab.slice p ((B.slab.slice p).inverse φ) v = φ v :=
  DFunLike.congr_fun ((PhaseSlab.slice_invertible (D := B.slab) hp).self_apply_inverse φ) v

theorem coLength_sq (φ : Space →L[ℝ] ℝ) :
    B.coLength p φ^2 = φ ((B.slab.slice p).inverse φ) := by
  rw [coLength,B.length_sq hp,B.dual_pair hp]

theorem pair_le (φ : Space →L[ℝ] ℝ) (v : Space) :
    |φ v| ≤ B.coLength p φ * B.slab.length p v := by
  rw [← B.dual_pair hp φ v]
  exact (B.slab.riemannian p.1 hp).abs_inner_le p.2 _ _

/-- `|φ|` is the largest value of φ on vectors of length one, multiplied with the length. -/
theorem coLength_spec (φ : Space →L[ℝ] ℝ) :
    (∀ v, |φ v| ≤ B.coLength p φ * B.slab.length p v) ∧
      ∃ v, B.slab.length p v = B.coLength p φ ∧ φ v = B.coLength p φ^2 :=
  ⟨B.pair_le hp φ,_,rfl,(B.coLength_sq hp φ).symm⟩

theorem normal_projN (α : Sphere) (v : Space) :
    B.slab.slice p (projN B.phase p α v) (B.N p α) = 0 :=
  PhaseSlab.projN_normal B.phase hp (mem_univ α) v

theorem projN_length (α : Sphere) (v : Space) :
    B.slab.length p (projN B.phase p α v) ≤ B.slab.length p v := by
  obtain ⟨w,hw⟩ : ∃ w, w = projN B.phase p α v := ⟨_,rfl⟩
  have h1 : v = w + B.slab.slice p v (B.N p α) • B.N p α := by
    rw [hw,PhaseSlab.projN_apply]
    exact (sub_add_cancel _ _).symm
  have h2 : B.slab.slice p w (B.N p α) = 0 := hw ▸ B.normal_projN hp α v
  have h3 : B.slab.slice p (B.N p α) (B.N p α) = 1 :=
    PhaseSlab.normal_unit B.phase (p := p) hp (mem_univ α)
  have h4 : B.slab.slice p (B.N p α) w = 0 := (B.slice_symm hp _ _ _).trans h2
  refine (sq_le_sq₀ (length_nonneg _ _ _) (length_nonneg _ _ _)).mp ?_
  rw [B.length_sq hp,B.length_sq hp,← hw]
  generalize B.slab.slice p v (B.N p α) = c at h1
  rw [h1]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h2,h3,h4]
  nlinarith [sq_nonneg c]

/-- `|φ|_P|` is the length of the restriction of φ to the plane `N_α^⊥`. -/
theorem tanLength_spec (α : Sphere) (φ : Space →L[ℝ] ℝ) :
    (∀ v, B.slab.slice p v (B.N p α) = 0 → |φ v| ≤ B.tanLength p α φ * B.slab.length p v) ∧
      (∃ v, B.slab.slice p v (B.N p α) = 0 ∧ B.slab.length p v ≤ B.tanLength p α φ ∧
        φ v = B.tanLength p α φ^2) ∧ B.tanLength p α φ ≤ B.coLength p φ := by
  have h1 (v : Space) (hv : B.slab.slice p v (B.N p α) = 0) :
      |φ v| ≤ B.tanLength p α φ * B.slab.length p v := by
    have h2 := B.pair_le hp (φ.comp (projN B.phase p α)) v
    rwa [ContinuousLinearMap.comp_apply,PhaseSlab.projN_eq B.phase hv] at h2
  obtain ⟨w,hw⟩ : ∃ w, w = projN B.phase p α
    ((B.slab.slice p).inverse (φ.comp (projN B.phase p α))) := ⟨_,rfl⟩
  have h3 : B.slab.slice p w (B.N p α) = 0 := hw ▸ B.normal_projN hp α _
  have h4 : B.slab.length p w ≤ B.tanLength p α φ := hw ▸ B.projN_length hp α _
  have h5 : φ w = B.tanLength p α φ^2 := by
    rw [tanLength,B.coLength_sq hp,hw]
    rfl
  refine ⟨h1,⟨w,h3,h4,h5⟩,?_⟩
  have h6 := (le_abs_self _).trans (B.pair_le hp φ w)
  rw [h5] at h6
  have h7 := h6.trans (mul_le_mul_of_nonneg_left h4 (B.coLength_nonneg φ))
  by_contra h8
  push Not at h8
  have h9 : 0 < B.tanLength p α φ := (B.coLength_nonneg φ).trans_lt h8
  nlinarith

omit hp

/-- The normal is smooth on the slab up to the caps, at each fixed angle. -/
theorem N_smooth (α : Sphere) : Slab.Smooth (Icc 0 S) fun p => B.N p α := fun z hz =>
  (B.neg_phase.smooth_V_ext α z hz).congr (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact B.neg_V hq.1 α)

variable {B}

section Borel

variable {φ : ℝ × Space → Space →L[ℝ] ℝ}
    (hφ : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict φ))
include hφ

/-- The lengths of a Borel covector field are Borel on the slab. -/
theorem coLength_borel :
    Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => B.coLength p (φ p)) := by
  have h1 : ContinuousOn (fun p => (B.slab.slice p).inverse) (Icc 0 S ×ˢ (univ : Set Space)) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (g := (ContinuousLinearMap.inverse : (Space →L[ℝ] Space →L[ℝ] ℝ) → _))
      ((PhaseSlab.slice_invertible (D := B.slab) hp.1).contDiffAt_map_inverse (n := 0)).continuousAt
      ((B.slice_smooth p hp).regular hp).continuousWithinAt
  have h2 : (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict (fun p => B.coLength p (φ p)) = fun p =>
      √(φ p.val ((B.slab.slice p.val).inverse (φ p.val))) := funext fun p => by
    change B.coLength p.val (φ p.val) = _
    rw [← B.coLength_sq p.2.1,Real.sqrt_sq (B.coLength_nonneg _)]
  rw [h2]
  exact dual_continuous.measurable.comp
    ((continuousOn_iff_continuous_restrict.mp h1).measurable.prodMk hφ)

theorem tanLength_borel (α : Sphere) :
    Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => B.tanLength p α (φ p)) := by
  have h1 : ContinuousOn (fun p => projN B.phase p α) (Icc 0 S ×ˢ (univ : Set Space)) := by
    have h2 : ContinuousOn (fun p => B.N p α) (Icc 0 S ×ˢ (univ : Set Space)) :=
      fun p hp => ((B.N_smooth α p hp).regular hp).continuousWithinAt
    have h3 : ContinuousOn (fun p => B.slab.slice p) (Icc 0 S ×ˢ (univ : Set Space)) :=
      fun p hp => ((B.slice_smooth p hp).regular hp).continuousWithinAt
    have h4 : (fun p => projN B.phase p α) = fun p => ContinuousLinearMap.id ℝ Space -
        ((B.slab.slice p).flip (B.N p α)).smulRight (B.N p α) := rfl
    rw [h4]
    exact Continuous.comp_continuousOn (f := fun p => (B.slab.slice p,B.N p α))
      projection_continuous (h3.prodMk h2)
  exact coLength_borel (φ := fun p => (φ p).comp (projN B.phase p α))
    (comp_continuous.measurable.comp
    (hφ.prodMk (continuousOn_iff_continuous_restrict.mp h1).measurable))

end Borel

/-! ### The norms -/

section Norms

variable {E : Type*} [NormedAddCommGroup E]

variable (B) in
/-- The norm `‖F‖_{v,α;U}` with the measure `dt dA_{t,v,α}` on the part of the face in U. The field
F is a real function, a round covector at α, or the length of a covector in the spatial or section
slot. -/
def regionNorm (U : Set (ℝ × Space)) (v : ℝ) (α : Sphere) (F : ℝ × Space → E) : ℝ≥0∞ :=
  eLpNorm F 2 ((face B.phase v α).restrict U)

variable (B) in
/-- The norm `‖F‖_{own,α,2}` is the supremum over the levels. -/
theorem ownNorm_region (F : ℝ × Space → E) :
    B.ownNorm 2 α (fun p => ‖F p‖ₑ) = ⨆ v, B.regionNorm univ v α F := by
  simp only [ownNorm,regionNorm,Measure.restrict_univ,eLpNorm_enorm]

variable {U : Set (ℝ × Space)} (hU : MeasurableSet U) (hs : U ⊆ Icc 0 S ×ˢ univ)
    {F : ℝ × Space → E}
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => ‖F p‖ₑ))
include hU hs hF

/-- The squared norm is the iterated integral over the sections, and the section integrals are Borel
in the time. -/
theorem regionNorm_sq (v : ℝ) (α : Sphere) :
    (Measurable fun t => ∫⁻ x, U.indicator (fun p => ‖F p‖ₑ^2) (t,x) ∂sectionArea B.phase t v α) ∧
    B.regionNorm U v α F^2 = ∫⁻ t in Icc 0 S, ∫⁻ x in {x | (t,x) ∈ U}, ‖F (t,x)‖ₑ^2
      ∂sectionArea B.phase t v α := by
  have h0 : Measurable (U.indicator fun p => ‖F p‖ₑ) := indicator_measurable hU hs hF
  have h1 : (U.indicator fun p => ‖F p‖ₑ^2) = fun p => (U.indicator fun p => ‖F p‖ₑ) p^2 := by
    funext p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp,indicator_of_mem hp]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp,zero_pow two_ne_zero]
  refine ⟨?_,?_⟩
  · have h2 := PhaseSlab.measurable_section_integral B.phase (Z := Unit)
      (f := fun z => U.indicator (fun p => ‖F p‖ₑ^2) z.2)
      ((h1 ▸ h0.pow_const 2).comp measurable_snd)
    exact h2.comp (g := fun z : Unit × ℝ × ℝ × Sphere => _)
      (f := fun t : ℝ => ((),t,v,α)) (by fun_prop)
  · have h2 := PhaseSlab.face_norm B.phase h0 hU v α
    have h3 : B.regionNorm U v α F =
        eLpNorm (U.indicator fun p => ‖F p‖ₑ) 2 ((face B.phase v α).restrict U) := by
      rw [regionNorm,← eLpNorm_enorm]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hU] with p hp
      exact (indicator_of_mem hp fun p => ‖F p‖ₑ).symm
    rw [h3,h2]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    refine setLIntegral_congr_fun (measurable_prodMk_left hU) fun x hx => ?_
    exact congrArg (· ^ 2) (indicator_of_mem (show (t,x) ∈ U from hx) fun p => ‖F p‖ₑ)

/-- In the chart at α the integrand `1_U|F|²J` is Borel for the positive smooth area density J, its
planar integrals are Borel in the time, and they give the squared norm. -/
theorem regionNorm_chart {A : ℝ} (hB : B.Charts A) (a : AngularBasis α) (v : ℝ) :
    let g : ℝ × R₂ → ℝ≥0∞ := fun z => ENNReal.ofReal (B.areaDensity a (z.1,(v,z.2))) *
      U.indicator (fun p => ‖F p‖ₑ^2) (z.1,B.chart a (z.1,(v,z.2)))
    (Slab.Smooth (Icc 0 S) (B.areaDensity a) ∧
      ∀ t ∈ Icc 0 S, ∀ y, 0 < B.areaDensity a (t,(v,y))) ∧
    Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set R₂)).restrict g) ∧
    Measurable ((Icc (0:ℝ) S).restrict fun t => ∫⁻ y, g (t,y)) ∧
    B.regionNorm U v α F^2 = ∫⁻ t in Icc 0 S, ∫⁻ y, g (t,y) := by
  intro g
  have hA := zero_lt_one.trans_le hB.one_le
  have h0 : Measurable (U.indicator fun p => ‖F p‖ₑ^2) := by
    refine indicator_measurable hU hs ?_
    exact hF.pow_const 2
  have hp : MapsTo (fun z : ℝ × R₂ => (z.1,(v,z.2))) (Icc 0 S ×ˢ univ) (Slab.side (Icc 0 S) _) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have h1 : ContinuousOn (fun z : ℝ × R₂ => B.areaDensity a (z.1,(v,z.2))) (Icc 0 S ×ˢ univ) :=
    (hB.areaDensity_smooth a).smooth.continuousOn.comp (by fun_prop) hp
  have h2 : ContinuousOn (fun z : ℝ × R₂ => (z.1,B.chart a (z.1,(v,z.2)))) (Icc 0 S ×ˢ univ) :=
    continuousOn_fst.prodMk ((hB.chart_smooth a).smooth.continuousOn.comp (by fun_prop) hp)
  have h3 : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set R₂)).restrict g) :=
    (continuousOn_iff_continuous_restrict.mp h1).measurable.ennreal_ofReal.mul
      (h0.comp (continuousOn_iff_continuous_restrict.mp h2).measurable)
  refine ⟨⟨hB.areaDensity_smooth a,fun t ht y =>
    (inv_pos.mpr (pow_pos hA 2)).trans_le (hB.areaDensity_bounds a ht (v,y)).2.1⟩,h3,?_,?_⟩
  · have h4 : Measurable fun q : Icc (0:ℝ) S × R₂ => g (q.1.val,q.2) :=
      h3.comp (g := (Icc (0:ℝ) S ×ˢ (univ : Set R₂)).restrict g)
        (f := fun q : Icc (0:ℝ) S × R₂ => ⟨(q.1.val,q.2),q.1.2,mem_univ _⟩)
        (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk)
    exact h4.lintegral_prod_right'
  · obtain ⟨-,h4⟩ := regionNorm_sq hU hs hF v α
    rw [h4]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have h5 : MeasurableSet {x | (t,x) ∈ U} := measurable_prodMk_left hU
    change ∫⁻ x in {x | (t,x) ∈ U}, ‖F (t,x)‖ₑ^2 ∂sectionArea B.phase t v α = _
    rw [← lintegral_indicator h5]
    exact hB.lintegral_section a ht v (h0.comp measurable_prodMk_left)

end Norms
end BufferSlab
end Curvature.Optical.Buffer
