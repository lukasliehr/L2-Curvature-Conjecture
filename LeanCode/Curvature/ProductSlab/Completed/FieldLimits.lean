import Curvature.ProductSlab.Completed.InteriorLimit
import Curvature.ProductSlab.Completed.SpatialPart

/-!
# Interior convergence of the fields of smooth waves

Step 2 and the first part of step 3 of `st:fd160-1:path-limit`. If a sequence of smooth functions
on the closed strip, their normal derivatives, spatial derivatives and sources converge in
`L²(dt dx)` on the cylinders, the functions converge in `H¹(dt dx)` in the interior. With the second
spatial derivatives and the spatial derivatives of `Tφ_j` the same holds for `e_pφ_j` and `Tφ_j`,
where the time derivative of `Tφ_j` is given by the splitting of the wave operator.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Framed (strip_dx_congr vel_contDiff frameD_smooth)
open Wave (dx)
open Wave.Normal

section Congr

variable {a b : ℝ} {f : ℕ → ℝ × Space → ℂ} {u u' : ℝ × Space → ℂ} {P : Fin 4 → ℝ × Space → ℂ}

theorem H1Limit.congr (h : H1Limit a b f u P) (hu : u =ᵐ[volume.restrict (strip a b)] u') :
    H1Limit a b f u' P := by
  refine ⟨fun i => (h.weak i).congr (ae_restrict_of_ae_restrict_of_subset openStrip_subset hu)
    EventuallyEq.rfl,fun c d r hc hd => (h.value c d r hc hd).congr fun j => eLpNorm_congr_ae ?_,
      h.first⟩
  have hs : Icc c d ×ˢ ball (0 : Space) r ⊆ strip a b :=
    prod_mono (Icc_subset_Icc hc.le hd.le) (subset_univ _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hu] with p hp
  rw [hp]

theorem Joint.strip_ae {v : ℝ → Space → ℂ} (hu : Joint a b v u) (hu' : Joint a b v u') :
    u =ᵐ[volume.restrict (strip a b)] u' := by
  rw [strip_measure,Measure.restrict_univ]
  exact hu.unique hu'

/-- The limit in the interior does not depend on the joint representative. -/
theorem H1Limit.of_joint {v : ℝ → Space → ℂ} (h : H1Limit a b f u P) (hu : Joint a b v u)
    (hu' : Joint a b v u') : H1Limit a b f u' P := h.congr (hu.strip_ae hu')

theorem CylinderLimit.of_joint {v : ℝ → Space → ℂ} (h : CylinderLimit a b f u)
    (hu : Joint a b v u) (hu' : Joint a b v u') : CylinderLimit a b f u' :=
  h.congr (fun _ _ _ => rfl) (hu.strip_ae hu')

end Congr

section Rules

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {f : ℝ × Space → ℂ}
  (hf : ContDiffOn ℝ ∞ f (strip a b)) {c : ℝ × Space → ℝ} (hc : ContDiffOn ℝ ∞ c (strip a b))
  {z : ℝ × Space} (hz : z ∈ strip a b)

theorem strip_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (hf : ContDiffOn ℝ ∞ f (strip a b)) : DifferentiableOn ℝ f (part a b univ) :=
  (hf.mono inter_subset_left).differentiableOn (by simp)

theorem strip_smooth_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hab : a < b)
    {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (strip a b)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (dx f i) (strip a b) :=
  (smooth_dx hab isOpen_univ (hf.mono inter_subset_left) i).mono fun p hp => ⟨hp,mem_univ p⟩

theorem strip_smooth_timeD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hab : a < b)
    {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (strip a b)) :
    ContDiffOn ℝ ∞ (timeD a b f) (strip a b) :=
  (smooth_timeD hab isOpen_univ (hf.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ p⟩

include hz

theorem timeD_vel : timeD a b f z = N.n z • N.vel f z := by
  rw [NormalMetric.vel,smul_smul,mul_inv_cancel₀ (N.n_pos hz).ne',one_smul]

include hf

/-- The mixed derivative `∂_t∂_if = (∂_in)Tf + n∂_i(Tf)`. -/
theorem timeD_dx_vel (i : Fin 3) : timeD a b (dx f i) z =
    N.n z • dx (N.vel f) i z + dx N.n i z • N.vel f z := by
  rw [timeD_dx N.lt isOpen_univ (hf.mono inter_subset_left) ⟨hz,mem_univ z⟩ i,
    strip_dx_congr (fun q hq => timeD_vel N hq) hz i]
  exact dx_smul isOpen_univ ⟨hz,mem_univ z⟩ (strip_diff N.smooth_n)
    (strip_diff (vel_contDiff N hf)) i

include hc

omit hf hc hz in
theorem dx_product (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b))
    (hc : ContDiffOn ℝ ∞ c (strip a b)) (hz : z ∈ strip a b) (i l : Fin 3) :
    dx (fun q => c q • dx f l q) i z = c z • dx (dx f l) i z + dx c i z • dx f l z :=
  dx_smul isOpen_univ ⟨hz,mem_univ z⟩ (strip_diff hc) (strip_diff (strip_smooth_dx hab hf l)) i

theorem timeD_product (l : Fin 3) : timeD a b (fun q => c q • dx f l q) z =
    c z • (N.n z • dx (N.vel f) l z + dx N.n l z • N.vel f z) + timeD a b c z • dx f l z := by
  rw [timeD_smul N.lt isOpen_univ ⟨hz,mem_univ z⟩ (strip_diff hc)
    (strip_diff (strip_smooth_dx N.lt hf l)),timeD_dx_vel N hf hz l]

end Rules

/-- Limits in `L²(dt dx)` on the cylinders for the fields of a sequence of functions on the strip:
the functions, their normal derivatives and their first spatial derivatives. -/
structure FirstLimits {a b Λ : ℝ} (N : NormalMetric a b Λ) (f : ℕ → ℝ × Space → ℂ)
    (φ w : ℝ × Space → ℂ) (g : Fin 3 → ℝ × Space → ℂ) : Prop where
  smooth : ∀ j, ContDiffOn ℝ ∞ (f j) (strip a b)
  position : CylinderLimit a b f φ
  velocity : CylinderLimit a b (fun j => N.vel (f j)) w
  gradient : ∀ i, CylinderLimit a b (fun j => dx (f j) i) (g i)

/-- The limits of the first order together with those of the spatial derivatives of the normal
derivative, of the second spatial derivatives and of the wave operator. -/
structure SecondLimits {a b Λ : ℝ} (N : NormalMetric a b Λ) (f : ℕ → ℝ × Space → ℂ)
    (φ w F : ℝ × Space → ℂ) (g k : Fin 3 → ℝ × Space → ℂ)
    (h : Fin 3 → Fin 3 → ℝ × Space → ℂ) : Prop extends FirstLimits N f φ w g where
  velocityGradient : ∀ i, CylinderLimit a b (fun j => dx (N.vel (f j)) i) (k i)
  second : ∀ i l, CylinderLimit a b (fun j => dx (dx (f j) l) i) (h i l)
  source : CylinderLimit a b (fun j => N.wave (f j)) F

section Interior

variable {a b Λ : ℝ} {N : NormalMetric a b Λ} {f : ℕ → ℝ × Space → ℂ} {φ w F : ℝ × Space → ℂ}
  {g k : Fin 3 → ℝ × Space → ℂ} {h : Fin 3 → Fin 3 → ℝ × Space → ℂ}

/-- Interior convergence of the functions in `H¹(dt dx)` with `∂_tφ = nw`. -/
theorem FirstLimits.interior (l : FirstLimits N f φ w g) :
    H1Limit a b f φ (Fin.cases (fun z => N.n z • w z) g) := by
  refine H1Limit.of_cylinder N.lt l.smooth l.position ?_ l.gradient
  exact (l.velocity.smul N.smooth_n.continuousOn).congr
    (fun j z hz => (timeD_vel N (f := f j) hz).symm) EventuallyEq.rfl

end Interior

section Chart

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ} (hc : D.Cut W lam K)
  {f : ℕ → ℝ × Space → ℂ} {φ w F : ℝ × Space → ℂ} {g k : Fin 3 → ℝ × Space → ℂ}
  {h : Fin 3 → Fin 3 → ℝ × Space → ℂ}

/-- Convergence of combinations of the second and first spatial derivatives. -/
theorem SecondLimits.combination {N : NormalMetric W.a W.b lam} (l : SecondLimits N f φ w F g k h)
    {α : Fin 3 → Fin 3 → ℝ × Space → ℝ} {β : Fin 3 → ℝ × Space → ℝ}
    (hα : ∀ i m, ContinuousOn (α i m) (strip W.a W.b))
    (hβ : ∀ c, ContinuousOn (β c) (strip W.a W.b)) :
    CylinderLimit W.a W.b (fun j z => ∑ i, ∑ m, α i m z • dx (dx (f j) m) i z +
      ∑ c, β c z • dx (f j) c z) fun z => ∑ i, ∑ m, α i m z • h i m z + ∑ c, β c z • g c z :=
  (CylinderLimit.sum _ fun i _ => CylinderLimit.sum _ fun m _ => (l.second i m).smul (hα i m)).add
    (CylinderLimit.sum _ fun c _ => (l.gradient c).smul (hβ c))

/-- Interior convergence of `e_pφ_j` in `H¹(dt dx)`. -/
theorem SecondLimits.frame (l : SecondLimits hc.normal f φ w F g k h) (p : Fin 3) :
    ∃ P, H1Limit W.a W.b (fun j => D.frameD p (f j)) (fun z => ∑ a, D.legAt p z a • g a z) P := by
  have hs (a : Fin 3) := D.leg_component W p a
  have hn := hc.normal.smooth_n
  refine ⟨_,H1Limit.of_cylinder W.lt (fun j => frameD_smooth (l.smooth j) p)
    (CylinderLimit.sum _ fun a _ => (l.gradient a).smul (hs a).continuousOn)
    (P₀ := fun z => ∑ a, (D.legAt p z a • (hc.normal.n z • k a z + dx hc.normal.n a z • w z) +
      timeD W.a W.b (fun q => D.legAt p q a) z • g a z))
    (P := fun i z => ∑ a, (D.legAt p z a • h i a z + dx (fun q => D.legAt p q a) i z • g a z))
    ?_ fun i => ?_⟩
  · refine (CylinderLimit.sum _ fun a _ => ((((l.velocityGradient a).smul hn.continuousOn).add
      (l.velocity.smul (strip_smooth_dx W.lt hn a).continuousOn)).smul (hs a).continuousOn).add
        ((l.gradient a).smul (strip_smooth_timeD W.lt (hs a)).continuousOn)).congr
          (fun j z hz => ?_) EventuallyEq.rfl
    have h₁ := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
      timeD_has isOpen_univ ((strip_diff (hs a)).smul
        (strip_diff (strip_smooth_dx W.lt (l.smooth j) a))) ⟨hz,mem_univ z⟩).derivWithin
          (uniqueDiffOn_Icc W.lt _ hz.1)
    refine Eq.trans ?_ h₁.symm
    exact Finset.sum_congr rfl fun a _ =>
      (timeD_product hc.normal (l.smooth j) (hs a) hz a).symm
  · refine (CylinderLimit.sum _ fun a _ => ((l.second i a).smul (hs a).continuousOn).add
      ((l.gradient a).smul (strip_smooth_dx W.lt (hs a) i).continuousOn)).congr
        (fun j z hz => ?_) EventuallyEq.rfl
    refine Eq.trans ?_ (dx_sum isOpen_univ ⟨hz,mem_univ z⟩ Finset.univ (fun a _ =>
      (strip_diff (hs a)).smul (strip_diff (strip_smooth_dx W.lt (l.smooth j) a))) i).symm
    exact Finset.sum_congr rfl fun a _ => (dx_product W.lt (l.smooth j) (hs a) hz i a).symm

/-- The operator `-F + Δφ + a·dφ` in the limit. -/
def limitTime (D : Framed S) (F : ℝ × Space → ℂ) (g : Fin 3 → ℝ × Space → ℂ)
    (h : Fin 3 → Fin 3 → ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  -F z + D.spatialOf z (WithLp.toLp 2 fun i => g i z)
    (WithLp.toLp 2 fun i => WithLp.toLp 2 fun m => h i m z)

/-- The second normal derivatives converge on the cylinders to `-F + Δφ + a·dφ`. -/
theorem SecondLimits.time (l : SecondLimits hc.normal f φ w F g k h) :
    CylinderLimit W.a W.b (fun j => hc.normal.vel (hc.normal.vel (f j)))
      (limitTime D F g h) := by
  refine (l.source.neg.add (l.combination hc.inverse_continuous hc.coeff_continuous)).congr
    (fun j z hz => ?_) (.of_forall fun z => ?_)
  · have h₁ := hc.split_complex (l.smooth j) hz
    rw [Framed.spatialOf_sum] at h₁
    refine Eq.trans (congrArg (-· + _) h₁) ?_
    exact neg_add_eq_iff_eq_add.mpr (by
      change _ = -hc.normal.vel (hc.normal.vel (f j)) z + _ + _
      abel)
  · rw [limitTime,Framed.spatialOf_sum]

/-- Interior convergence of `Tφ_j` in `H¹(dt dx)`, with `∂_tw = n(-F + Δφ + a·dφ)`. -/
theorem SecondLimits.normal (l : SecondLimits hc.normal f φ w F g k h) :
    H1Limit W.a W.b (fun j => hc.normal.vel (f j)) w
      (Fin.cases (fun z => hc.normal.n z • limitTime D F g h z) k) := by
  refine H1Limit.of_cylinder W.lt (fun j => vel_contDiff hc.normal (l.smooth j)) l.velocity ?_
    l.velocityGradient
  exact ((l.time hc).smul hc.normal.smooth_n.continuousOn).congr
    (fun j z hz => (timeD_vel hc.normal (f := hc.normal.vel (f j)) hz).symm) EventuallyEq.rfl

end Chart
end Curvature.ProductSlab
