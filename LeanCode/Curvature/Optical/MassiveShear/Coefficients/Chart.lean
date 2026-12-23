import Curvature.Optical.MassiveShear.Coefficients.InverseMap
import Curvature.Optical.MassiveShear.Symbols.Pull

/-!
# The inverse optical chart

For `st:fd116-1:coefficients`. The inverse `x(t,v,θ,y)` of the optical coordinates is smooth in
all variables up to the caps, and for bounded levels `(1+|x|²)^{1/2}` is comparable to
`r = (1+|y|²)^{1/2}`. A Cartesian array of order `s` becomes a function of `(t,v,y,θ)` all of whose
mixed derivatives in `(v,y,θ)` are `O(r^{-s})`, uniformly in `t`.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open Exterior.ScaledPhase (germ_pair)
open Sharp (X)
open Slab (Germ side)
open Sobolev (axis)

/-- A function of time, level, plane variable and angle which is smooth up to the caps and whose
mixed derivatives in `(v,y,θ)` decay like `(1+|y|²)^{-s/2}`, uniformly in time and for bounded
levels. -/
structure Decay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Box) (s : ℝ)
    (f : ℝ × (ℝ × X) × X → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc 0 B.S ×ˢ univ ×ˢ B.W)
  bound : ∀ (m : ℕ) (V : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 B.S, ∀ w : ℝ × X, |w.1| ≤ V →
    ∀ ϑ ∈ B.K, ‖iteratedFDeriv ℝ m (fun q => f (t,q)) (w,ϑ)‖ ≤ C * weight w.2 ^ (-s)

/-- Comparable weights have comparable powers. -/
theorem weight_power {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (hb : 0 < b) (h₁ : a ≤ c * b)
    (h₂ : b ≤ c * a) (s : ℝ) : a ^ (-s) ≤ c ^ |s| * b ^ (-s) := by
  have h₀ : 0 < c := zero_lt_one.trans_le hc
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs,Real.rpow_neg ha.le,Real.rpow_neg hb.le,← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hb s),inv_mul_le_iff₀ (Real.rpow_pos_of_pos ha s),mul_comm,
      ← Real.mul_rpow h₀.le ha.le]
    exact Real.rpow_le_rpow hb.le h₂ hs
  · rw [abs_of_nonpos hs,← Real.mul_rpow h₀.le hb.le]
    exact Real.rpow_le_rpow ha.le h₁ (neg_nonneg.mpr hs)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The phase has smooth local extensions across the caps. -/
theorem phase_germ {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    Germ (Icc 0 S) (G.phaseA P) (t,x,ϑ) := by
  have h := G.phase.smooth (chartAt Space x) (chart_mem_maximalAtlas x) P.ψ P.atlas t ht x
    (mem_chart_source _ x) (P.ang ϑ) ⟨P.ang_mem hϑ,mem_univ _⟩
  rw [P.ψ_ang hϑ] at h
  exact h

/-- The optical coordinates have smooth local extensions across the caps. -/
theorem map_germ {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    Germ (Icc 0 S) (G.mapA P) (t,x,ϑ) := by
  have hz : (t,x,ϑ) ∈ side (Icc 0 S) (Space × X) := ⟨ht,mem_univ _⟩
  have h₁ := G.phase_germ P ht x hϑ
  have h₂ : Germ (Icc 0 S) (fun z : ℝ × Space × X => z.2.2) (t,x,ϑ) :=
    ⟨univ,_,isOpen_univ,mem_univ _,(contDiff_snd.comp contDiff_snd).contDiffOn,.rfl⟩
  have hs : ContDiffOn ℝ ∞ (fun q : (ℝ × ((Space × X) →L[ℝ] ℝ)) × X =>
      ((q.1.1,∑ m, q.1.2 (0,P.vel m q.2) • (axis m : X)) : ℝ × X)) {q | q.2 ∈ P.W} := by
    refine (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (ContDiffOn.sum fun m _ => ?_)
    refine ContDiffOn.smul (ContDiffOn.clm_apply (contDiff_snd.comp contDiff_fst).contDiffOn
      (contDiffOn_const.prodMk ((P.vel_smooth m).comp contDiffOn_snd fun q hq => hq)))
        contDiffOn_const
  have h₃ := (germ_pair (germ_pair h₁ h₁.spatial) h₂).postcomp hz
    (P.isOpen.preimage continuous_snd) hϑ hs
  refine h₃.congr ?_
  have hn : ∀ᶠ z : ℝ × Space × X in 𝓝[side (Icc 0 S) (Space × X)] (t,x,ϑ), z.2.2 ∈ P.W :=
    mem_nhdsWithin_of_mem_nhds
      ((P.isOpen.preimage (continuous_snd.comp continuous_snd)).mem_nhds hϑ)
  filter_upwards [hn,self_mem_nhdsWithin] with z h₄ h₅
  have hd : z ∈ (G.box P.toWindow).dom := ⟨h₅.1,mem_univ _,h₄⟩
  refine Prod.ext (G.mapA_fst P z).symm (PiLp.ext fun m => ?_)
  rw [G.mapA_snd_eq P hd]
  exact sum_axis_apply (fun m => sθ (G.phaseA P) z (P.vel m z.2.2)) m

/-- The inverse optical chart `x(t,v,θ,y)`. -/
def invA (w : ℝ × (ℝ × X) × X) : Space :=
  Function.invFun (fun x => G.mapA P (w.1,x,w.2.2)) w.2.1

section Coordinates

variable {G} (hc : G.Coordinates) {t : ℝ} (ht : t ∈ Icc 0 S)
include hc ht

theorem Coordinates.map_inv (w : ℝ × X) (ϑ : X) : G.mapA P (t,G.invA P (t,w,ϑ),ϑ) = w :=
  Function.invFun_eq ((hc.bijective P ht ϑ).2 w)

theorem Coordinates.inv_map (x : Space) (ϑ : X) : G.invA P (t,G.mapA P (t,x,ϑ),ϑ) = x :=
  Function.leftInverse_invFun (hc.bijective P ht ϑ).1 x

end Coordinates

variable {G} (hc : G.Coordinates) (h : G.Exterior)
include hc h

/-- The inverse chart has smooth local extensions across the caps. -/
theorem Coordinates.inv_germ {t : ℝ} (ht : t ∈ Icc 0 S) (w : ℝ × X) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    Germ (Icc 0 S) (G.invA P) (t,w,ϑ) := by
  let f : ℝ × Space × X → Space := fun z => join.symm (G.mapA P z)
  let g : ℝ × Space × X → Space := fun z => G.invA P (z.1,join z.2.1,z.2.2)
  have hf : ∀ t ∈ Icc 0 S, ∀ x, ∀ ϑ ∈ P.W, Germ (Icc 0 S) f (t,x,ϑ) := fun t ht x ϑ hϑ =>
    (G.map_germ P ht x hϑ).postcomp ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _)
      join.symm.contDiff.contDiffOn
  have hd : ∀ t ∈ Icc 0 S, ∀ x, ∀ ϑ ∈ P.W,
      (fderiv ℝ (fun z => f (t,z,ϑ)) x).IsInvertible := by
    intro t ht x ϑ hϑ
    have h₁ := Symbol.hasFDerivAt_position (h.mapA P).smooth ht x hϑ
    obtain ⟨e,he⟩ := hc.map_invertible P h (z := (t,x,ϑ)) ⟨ht,mem_univ _,hϑ⟩
    have h₂ : HasFDerivAt (fun z => f (t,z,ϑ))
        ((join.symm : ℝ × X →L[ℝ] Space).comp (sx (G.mapA P) (t,x,ϑ))) x :=
      join.symm.hasFDerivAt.comp x h₁
    rw [h₂.fderiv,← he]
    exact ⟨e.trans join.symm,rfl⟩
  have hg : Germ (Icc 0 S) g (t,join.symm w,ϑ) := by
    refine germ_inverse P.isOpen hf hd (fun t ht ϑ _ x => ?_) (fun t ht ϑ _ y => ?_) ht _ hϑ
    · change G.invA P (t,join (join.symm (G.mapA P (t,x,ϑ))),ϑ) = x
      rw [join.apply_symm_apply,hc.inv_map P ht]
    · change join.symm (G.mapA P (t,G.invA P (t,join y,ϑ),ϑ)) = y
      rw [hc.map_inv P ht,join.symm_apply_apply]
  have ha : ContDiff ℝ ∞ fun q : ℝ × (ℝ × X) × X => (q.1,join.symm q.2.1,q.2.2) :=
    contDiff_fst.prodMk ((join.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have h₃ := Slab.Germ.precomp (a := fun q : ℝ × (ℝ × X) × X => (q.1,join.symm q.2.1,q.2.2))
    (p := (t,w,ϑ)) hg isOpen_univ (mem_univ _) ha.contDiffOn fun q hq => ⟨hq.1,mem_univ _⟩
  refine h₃.congr (.of_forall fun q => ?_)
  change G.invA P (q.1,join (join.symm q.2.1),q.2.2) = _
  rw [join.apply_symm_apply]

/-- The inverse chart is smooth in all variables up to the caps. -/
theorem Coordinates.inv_smooth : ContDiffOn ℝ ∞ (G.invA P) (Icc 0 S ×ˢ univ ×ˢ P.W) :=
  fun q hq => ((hc.inv_germ P h hq.1 q.2.1 hq.2.2).regular ⟨hq.1,mem_univ _⟩).mono
    fun _ hz => ⟨hz.1,mem_univ _⟩

theorem Coordinates.inv_at {t : ℝ} (ht : t ∈ Icc 0 S) (w : ℝ × X) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    ContDiffAt ℝ ∞ (fun q => G.invA P (t,q)) (w,ϑ) :=
  ((hc.inv_smooth P h).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun q (hq : q ∈ (univ : Set (ℝ × X)) ×ˢ P.W) => ⟨ht,hq⟩).contDiffAt
      ((isOpen_univ.prod P.isOpen).mem_nhds ⟨mem_univ _,hϑ⟩)

/-- For bounded levels the weights of the position and of the plane variable are comparable. -/
theorem Coordinates.weights (V : ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ t ∈ Icc 0 S, ∀ w : ℝ × X, |w.1| ≤ V →
    ∀ ϑ ∈ P.K, weight (G.invA P (t,w,ϑ)) ≤ c * weight w.2 ∧
      weight w.2 ≤ c * weight (G.invA P (t,w,ϑ)) := by
  obtain ⟨C,h₀,hC⟩ := (h.errorE P).value
  have hS := G.pos
  refine ⟨2 + |V| + S + 2*C,by linarith [abs_nonneg V],fun t ht w hw ϑ hϑ => ?_⟩
  set x := G.invA P (t,w,ϑ) with hx
  have h₁ : w = (t,0) + P.frameL ϑ x + G.errorE P (t,x,ϑ) := by
    rw [← G.mapA_eq P (z := (t,x,ϑ)) ⟨ht,mem_univ _,P.subset hϑ⟩,hx,hc.map_inv P ht]
  have h₂ : ‖G.errorE P (t,x,ϑ)‖ ≤ C := (hC t ht x ϑ hϑ).trans
    (mul_le_of_le_one_right h₀ (Real.rpow_le_one_of_one_le_of_nonpos (one_le_weight x)
      (by norm_num)))
  have h₃ : (P.frameL ϑ x).1 = w.1 - t - (G.errorE P (t,x,ϑ)).1 := by
    have h₄ := congrArg Prod.fst h₁
    change w.1 = t + (P.frameL ϑ x).1 + (G.errorE P (t,x,ϑ)).1 at h₄
    linarith
  have h₄ : w.2 = (P.frameL ϑ x).2 + (G.errorE P (t,x,ϑ)).2 := by
    have h₅ := congrArg Prod.snd h₁
    change w.2 = 0 + (P.frameL ϑ x).2 + (G.errorE P (t,x,ϑ)).2 at h₅
    rwa [zero_add] at h₅
  have h₅ : ‖w.2‖ ≤ ‖x‖ + C := by
    rw [h₄]
    exact (norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans (P.frameL_le ϑ x))
      ((norm_snd_le _).trans h₂))
  have h₆ : ‖x‖ ≤ |V| + S + 2*C + ‖w.2‖ := by
    have h₇ : ‖(P.frameL ϑ x).1‖ ≤ |V| + S + C := by
      rw [h₃]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        ((norm_fst_le _).trans h₂))
      · exact hw.trans (le_abs_self V)
      · rw [Real.norm_of_nonneg ht.1]
        exact ht.2
    have h₈ : ‖(P.frameL ϑ x).2‖ ≤ ‖w.2‖ + C := by
      rw [← sub_eq_iff_eq_add.mpr h₄]
      exact (norm_sub_le _ _).trans (add_le_add_right ((norm_snd_le _).trans h₂) _)
    linarith [P.le_frameL ϑ x]
  have h₇ := one_le_weight x
  have h₈ := one_le_weight w.2
  have h₉ := norm_le_weight x
  have h₁₀ := norm_le_weight w.2
  have hV := abs_nonneg V
  constructor
  · refine (weight_le x).trans ?_
    nlinarith [mul_nonneg hV (sub_nonneg.mpr h₈),mul_nonneg hS.le (sub_nonneg.mpr h₈),
      mul_nonneg h₀ (sub_nonneg.mpr h₈)]
  · refine (weight_le w.2).trans ?_
    nlinarith [mul_nonneg hV (sub_nonneg.mpr h₇),mul_nonneg hS.le (sub_nonneg.mpr h₇),
      mul_nonneg h₀ (sub_nonneg.mpr h₇)]

/-- The optical coordinates of a patch as a family of charts with inverse. -/
theorem Coordinates.inverse : Inverse P.toWindow (fun (t : Icc 0 S) q => G.mapA P (t,q))
    (fun t q => G.invA P (t,q)) fun t q => G.invC P (t,q) where
  smooth t x _ hϑ := Symbol.at_time (h.mapA P).smooth t.2 x hϑ
  regular t w _ hϑ := hc.inv_at P h t.2 w hϑ
  right t w ϑ _ := hc.map_inv P t.2 w ϑ
  inv t x ϑ hϑ v := hc.invC_map P h (z := (t,x,ϑ)) ⟨t.2,mem_univ _,hϑ⟩ v
  order_C := (hc.invC_zero P h).order
  order_θ := (h.map_angle P).order

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {u : ℝ × Space × X → F}

/-- An array of order `s` in the optical coordinates. -/
theorem Coordinates.pull (hu : Symbol (G.box P.toWindow) s u) :
    Decay (G.box P.toWindow) s fun w => u (w.1,G.invA P w,w.2.2) := by
  refine ⟨hu.smooth.comp (contDiffOn_fst.prodMk ((hc.inv_smooth P h).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn)) fun q hq => ⟨hq.1,mem_univ _,hq.2.2⟩,
    fun m V => ?_⟩
  obtain ⟨A,h₀,hA⟩ := (hc.inverse P h).pull hu.order m
  obtain ⟨c,h₁,hc'⟩ := hc.weights P h V
  refine ⟨A * c ^ |s|,by positivity,fun t ht w hw ϑ hϑ => (hA ⟨t,ht⟩ w ϑ hϑ).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_power h₁ (weight_pos _) (weight_pos _)
    (hc' t ht w hw ϑ hϑ).1 (hc' t ht w hw ϑ hϑ).2 s) h₀

/-- The derivative in the labels of an array, at a fixed time and angle. -/
theorem Coordinates.pull_deriv (hu : ContDiffOn ℝ ∞ u (G.box P.toWindow).dom) {t : ℝ}
    (ht : t ∈ Icc 0 S) (w : ℝ × X) {ϑ : X} (hϑ : ϑ ∈ P.W) :
    HasFDerivAt (fun w => u (t,G.invA P (t,w,ϑ),ϑ))
      ((sx u (t,G.invA P (t,w,ϑ),ϑ)).comp (G.invC P (t,G.invA P (t,w,ϑ),ϑ))) w :=
  (hc.inverse P h).pull_fst (u := fun (t : Icc 0 S) q => u (t,q)) ⟨t,ht⟩ w hϑ
    ((Symbol.at_time hu ht _ hϑ).differentiableAt (by simp))

end Geometry
end Curvature.Optical.MassiveShear
