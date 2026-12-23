import Curvature.ProductSlab.Atoms.Local

/-!
# Frame derivatives of the phases, jointly in the point and the angle

For Lemma `st:fd161-2:radial-cap`. The phases are smooth functions of the point and of the frequency
`ξ ≠ 0` with `ω = ξ/|ξ|`, up to both time faces. Hence the derivatives `e_ju_{σ,ω}`, `0 ≤ j ≤ 3`,
are continuous on the closed slab times the sphere, and `|du_{σ,ω}|` is bounded on every cylinder.
-/

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Initial.Differentiate (unit)
open Optical.NormalizedPhase.Interval (incl fwd fwd_smooth mem_source chart_apply)
open Restart.Completed.Annular (exists_extension frequency_smooth smoothScalar_iff unit_sphere)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Joint

variable {S : ℝ} {u : Sphere → Point 3 → ℝ}

/-- The points of the slab with the frequencies away from the origin. -/
def cone (S : ℝ) : Set (Point 3 × Space) := strip 0 S ×ˢ {0}ᶜ

theorem cone_unique (hS : 0 < S) : UniqueDiffOn ℝ (cone S) :=
  ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ).prod isOpen_compl_singleton.uniqueDiffOn

theorem strip_unique (hS : 0 < S) : UniqueDiffOn ℝ (strip 0 S : Set (Point 3)) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem sphere_ne (θ : Sphere) : θ.val ≠ 0 := by
  rw [← norm_ne_zero_iff,mem_sphere_zero_iff_norm.mp θ.property]
  exact one_ne_zero

theorem sphere_cone {p : Point 3} (hp : p ∈ strip 0 S) (θ : Sphere) : (p,θ.val) ∈ cone S :=
  ⟨hp,sphere_ne θ⟩

/-- A jointly smooth family is smooth in the point and the frequency, up to the time faces. -/
theorem JointlySmooth.frequency (hS : 0 < S) (hu : JointlySmooth S u) :
    ContDiffOn ℝ ∞ (fun w : Point 3 × Space => u (unit w.2) w.1) (cone S) := by
  rintro ⟨p,ξ⟩ ⟨hp,hξ⟩
  let J := Time.Domain.closedInterval hS
  let q : J × Space := (⟨p.1,hp.1⟩,p.2)
  obtain ⟨r,hr,V,hV,he⟩ := exists_extension (smoothScalar_iff.mp (hu.1 hS))
    (mem_extChartAt_source (I := Optical.NormalizedPhase.Interval.model) q)
  obtain ⟨O,hO,hs⟩ := isOpen_induced_iff.mp (J.preferred q.1).open_source
  have hf : ContDiff ℝ ∞ fun w : Point 3 × Space => (fwd q w.1,w.2) :=
    ((fwd_smooth q).comp contDiff_fst).prodMk contDiff_snd
  have hq := chart_apply (mem_extChartAt_source (I := Optical.NormalizedPhase.Interval.model) q)
  have hk {w : Point 3 × Space} (hw : w ∈ cone S) (h₁ : w.1.1 ∈ O)
      (h₂ : fwd q w.1 ∈ closedBall (fwd q p) r) : u (unit w.2) w.1 = V (fwd q w.1,unit w.2) := by
    let z : J × Space := (⟨w.1.1,hw.1.1⟩,w.1.2)
    have hz : z ∈ (extChartAt Optical.NormalizedPhase.Interval.model q).source :=
      mem_source.mpr (hs ▸ h₁)
    have h := he z hz (by rw [chart_apply hz,hq]; exact h₂) (unit w.2)
    rw [chart_apply hz] at h
    exact h.symm
  have hp₁ : p.1 ∈ O := by
    have h : q.1 ∈ (J.preferred q.1).source := mem_source.mp (mem_extChartAt_source q)
    rw [← hs] at h
    exact h
  have hm : MapsTo (fun w : Point 3 × Space => (fwd q w.1,w.2)) (cone S) (univ ×ˢ {0}ᶜ) :=
    fun w hw => ⟨mem_univ _,hw.2⟩
  have hc : ContDiffWithinAt ℝ ∞ (fun w : Point 3 × Space => V (fwd q w.1,unit w.2)) (cone S)
      (p,ξ) := ContDiffWithinAt.comp (g := fun w : Point 3 × Space => V (w.1,unit w.2))
    (f := fun w : Point 3 × Space => (fwd q w.1,w.2)) (p,ξ)
      (frequency_smooth hV (fwd q p,ξ) ⟨mem_univ _,hξ⟩) hf.contDiffAt.contDiffWithinAt hm
  refine hc.congr_of_eventuallyEq ?_ (hk ⟨hp,hξ⟩ hp₁ (mem_closedBall_self hr.le))
  have h₁ : ∀ᶠ w : Point 3 × Space in 𝓝 (p,ξ), w.1.1 ∈ O :=
    (hO.preimage (continuous_fst.comp continuous_fst)).mem_nhds hp₁
  have h₂ : ∀ᶠ w : Point 3 × Space in 𝓝 (p,ξ), fwd q w.1 ∈ closedBall (fwd q p) r :=
    ((fwd_smooth q).continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds _ hr)
  filter_upwards [nhdsWithin_le_nhds h₁,nhdsWithin_le_nhds h₂,self_mem_nhdsWithin] with w a b c
  exact hk c a b

theorem JointlySmooth.continuous (hS : 0 < S) (hu : JointlySmooth S u) :
    ContinuousOn (fun z : Point 3 × Sphere => u z.2 z.1) (strip 0 S ×ˢ univ) := by
  refine ((hu.frequency hS).continuousOn.comp (f := fun z : Point 3 × Sphere => (z.1,z.2.val))
    (by fun_prop) fun z hz => sphere_cone hz.1 z.2).congr fun z _ => ?_
  rw [Function.comp_apply,unit_sphere]

/-- The derivative in the point of one phase is the partial derivative of the joint function. -/
theorem JointlySmooth.hasDeriv (hS : 0 < S) (hu : JointlySmooth S u) {p : Point 3}
    (hp : p ∈ strip 0 S) (θ : Sphere) : HasFDerivWithinAt (u θ)
      ((fderivWithin ℝ (fun w : Point 3 × Space => u (unit w.2) w.1) (cone S) (p,θ.val)).comp
        (ContinuousLinearMap.inl ℝ (Point 3) Space)) (strip 0 S) p := by
  have h := ((hu.frequency hS).differentiableOn (by simp) (p,θ.val)
    (sphere_cone hp θ)).hasFDerivWithinAt
  have h' := h.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p θ.val).hasFDerivWithinAt
    (fun q hq => sphere_cone hq θ : MapsTo (fun q : Point 3 => (q,θ.val)) (strip 0 S) (cone S))
  refine h'.congr (fun q _ => ?_) ?_ <;> rw [Function.comp_apply,unit_sphere]

/-- The derivatives of the phases in the point are jointly continuous with the angle. -/
theorem JointlySmooth.deriv_continuous (hS : 0 < S) (hu : JointlySmooth S u) :
    ContinuousOn (fun z : Point 3 × Sphere => fderivWithin ℝ (u z.2) (strip 0 S) z.1)
      (strip 0 S ×ˢ univ) := by
  have h := ((hu.frequency hS).fderivWithin (cone_unique hS) (m := ∞) le_rfl).continuousOn.comp
    (f := fun z : Point 3 × Sphere => (z.1,z.2.val)) (s := strip 0 S ×ˢ univ) (by fun_prop)
      fun z hz => sphere_cone hz.1 z.2
  refine (h.clm_comp (continuousOn_const
    (c := ContinuousLinearMap.inl ℝ (Point 3) Space))).congr fun z hz => ?_
  exact (hu.hasDeriv hS hz.1 z.2).fderivWithin (strip_unique hS _ hz.1)

theorem JointlySmooth.fixed (hS : 0 < S) (hu : JointlySmooth S u) (θ : Sphere) :
    ContDiffOn ℝ ∞ (u θ) (strip 0 S) :=
  ((hu.frequency hS).comp (f := fun p : Point 3 => (p,θ.val)) (by fun_prop)
    fun p hp => sphere_cone hp θ).congr fun p _ => by rw [Function.comp_apply,unit_sphere]

end Joint

namespace Product

variable {S : ℝ} (P : Product S) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives `e₀v = n⁻¹∂_tv` and `e_iv` in the adapted frame of the slab. -/
def legD (j : Fin 4) (v : Point 3 → V) (p : Point 3) : V :=
  Fin.cases (P.normal v p) (fun i => P.d i v p) j

theorem legD_zero (v : Point 3 → V) (p : Point 3) : P.legD 0 v p = P.normal v p := rfl

theorem legD_succ (i : Fin 3) (v : Point 3 → V) (p : Point 3) :
    P.legD i.succ v p = P.d i v p := rfl

/-- The vectors `e₀ = n⁻¹∂_t` and `e_i` of the adapted frame. -/
def leg (j : Fin 4) (p : Point 3) : Point 3 := Fin.cases ((P.n p)⁻¹,0) (fun i => (0,P.e i p)) j

theorem leg_continuous (j : Fin 4) : ContinuousOn (P.leg j) (strip 0 S) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (P.smooth_n.continuousOn.inv₀ fun p hp => (P.lapse_pos hp).ne').prodMk
      continuousOn_const
  · exact continuousOn_const.prodMk (P.smooth_e i).continuousOn

/-- The frame derivatives are the values of the derivative on the closed slab. -/
theorem legD_eq (hS : 0 < S) (j : Fin 4) {v : Point 3 → V} {p : Point 3} (hp : p ∈ strip 0 S)
    (hv : DifferentiableWithinAt ℝ v (strip 0 S) p) :
    P.legD j v p = fderivWithin ℝ v (strip 0 S) p (P.leg j p) := by
  have h := hv.hasFDerivWithinAt
  refine Fin.cases ?_ (fun i => ?_) j
  · have hc : HasDerivWithinAt (fun s : ℝ => ((s,p.2) : Point 3)) ((1:ℝ),(0:Space)) (Icc 0 S) p.1 :=
      (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
    have hm : MapsTo (fun s : ℝ => ((s,p.2) : Point 3)) (Icc 0 S) (strip 0 S) :=
      fun s hs => ⟨hs,mem_univ _⟩
    have h' := (h.comp_hasDerivWithinAt p.1 hc hm).derivWithin (uniqueDiffOn_Icc hS _ hp.1)
    have he : P.leg 0 p = (P.n p)⁻¹ • ((1:ℝ),(0:Space)) := by
      refine Prod.ext ?_ ?_
      · exact (mul_one _).symm
      · exact (smul_zero _).symm
    rw [legD_zero,he,map_smul]
    exact congrArg ((P.n p)⁻¹ • ·) h'
  · have hc := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt (s := univ)
    have hm : MapsTo (fun y : Space => ((p.1,y) : Point 3)) univ (strip 0 S) :=
      fun y _ => ⟨hp.1,mem_univ _⟩
    have h' := (hasFDerivWithinAt_univ.mp (h.comp p.2 hc hm)).fderiv
    exact congrArg (fun T : Space →L[ℝ] V => T (P.e i p)) h'

variable (hS : 0 < S) (ε : Sign)
include hS

/-- The derivatives `e_ju_{σ,ω}` are continuous on the closed slab times the sphere. -/
theorem frame_continuous (j : Fin 4) : ContinuousOn
    (fun z : Point 3 × Sphere => P.legD j (P.u ε z.2) z.1) (strip 0 S ×ˢ univ) := by
  refine (((P.smooth_u ε).deriv_continuous hS).clm_apply ((P.leg_continuous j).comp
    continuousOn_fst fun z hz => hz.1)).congr fun z hz => ?_
  exact P.legD_eq hS j hz.1 (((P.smooth_u ε).fixed hS z.2).differentiableOn (by simp) _ hz.1)

theorem slope_continuous : ContinuousOn
    (fun z : Point 3 × Sphere => ‖P.grad (P.u ε z.2) z.1‖) (strip 0 S ×ˢ univ) :=
  ((PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i : Fin 3 => P.frame_continuous hS ε i.succ)).norm

/-- One bound of `|du_{σ,ω}|` on a cylinder for both signs and all angles. -/
theorem exists_slope (L : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ε : Sign) (θ : Sphere),
    ∀ p ∈ Impulse.cylinder S L, ‖P.grad (P.u ε θ) p‖ ≤ M := by
  have hK := (Impulse.cylinder_compact S L).prod (isCompact_univ (X := Sphere))
  choose M hM using fun ε : Sign => hK.exists_bound_of_continuousOn
    ((P.slope_continuous hS ε).mono (prod_mono (cylinder_strip L) Subset.rfl))
  refine ⟨∑ ε, |M ε|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun ε θ p hp => ?_⟩
  have h := hM ε (p,θ) ⟨hp,mem_univ θ⟩
  rw [norm_norm] at h
  exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun ε => |M ε|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ε)))

end Product

end Curvature.ProductSlab.FixedPhase
