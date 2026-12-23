import Curvature.Geometry.NormalFoliation.Hessian
import Curvature.Optical.Buffer.LabelDensity
import Curvature.Optical.InitialCap.Expansion.Operators

/-!
# The first order fields as functions of the coefficients and their gradients

For Lemma `st:fd152-3:screen-jets`. At one point of a slice let `q = (g,n,p)` and collect the small
variables `ξ = (D_x(g,n,p),k)`. The null lapse, the normal and the projection are smooth functions
of `q` on the open set where `g` is invertible, `n ≠ 0` and `p(g⁻¹p) > 0`. The fields `χ`, `ζ`,
`κ̄`, `d`, `ν` and `τ` are smooth functions of `(q,ξ)` which vanish for `ξ = 0`. A smooth function
of this kind and its derivative obey `|Φ(q,ξ)| ≤ C|ξ|` and `|DΦ(q,ξ)| ≤ C` for `q` in a compact set
and bounded `ξ`, by the mean value inequality. The set `Λ⁻¹I ≤ g ≤ ΛI`, `1/2 ≤ n ≤ 1`,
`1/2 ≤ |p| ≤ 3/2` is compact.
-/

open Set
open scoped ContDiff Topology
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space)
open Chart (Form Lin traceL koszul)
open Optical.InitialCap (koszulL koszulL_apply)

/-- A smooth function which vanishes for zero small variables is bounded by a multiple of them, with
a bounded derivative, uniformly over a compact set of coefficients. -/
theorem small_bound {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {Φ : E × V → F} (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ)) (h0 : ∀ q ∈ K, Φ (q,0) = 0) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ K, ∀ v, ‖v‖ ≤ M → ‖Φ (q,v)‖ ≤ C * ‖v‖ ∧ ‖fderiv ℝ Φ (q,v)‖ ≤ C := by
  have ho : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  have hc := (hΦ.continuousOn_fderiv_of_isOpen ho (by simp)).mono
    (prod_mono hKU (subset_univ (Metric.closedBall (0:V) M)))
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0:V) M)).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,fun q hq v hv => ?_⟩
  have hb (w : V) (hw : w ∈ Metric.closedBall (0:V) M) : ‖fderiv ℝ Φ (q,w)‖ ≤ max C 0 :=
    (hC (q,w) ⟨hq,hw⟩).trans (le_max_left _ _)
  have hv' : v ∈ Metric.closedBall (0:V) M := mem_closedBall_zero_iff.mpr hv
  have h₀ : (0:V) ∈ Metric.closedBall (0:V) M :=
    Metric.mem_closedBall_self ((norm_nonneg v).trans hv)
  refine ⟨?_,hb v hv'⟩
  have hd (w : V) (hw : w ∈ Metric.closedBall (0:V) M) :
      HasFDerivWithinAt (fun w => Φ (q,w)) ((fderiv ℝ Φ (q,w)).comp (.inr ℝ E V))
        (Metric.closedBall (0:V) M) w := by
    have hm : (q,w) ∈ U ×ˢ (univ : Set V) := ⟨hKU hq,mem_univ w⟩
    have h := ((hΦ.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
    exact (h.comp w (hasFDerivAt_prodMk_right q w)).hasFDerivWithinAt
  have h := (convex_closedBall (0:V) M).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (C := max C 0) (fun w hw => ((fderiv ℝ Φ (q,w)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E V)).trans
        (hb w hw))) h₀ hv'
  rwa [h0 q hq,sub_zero,sub_zero] at h

/-- The coefficients `(g,n,p)` of a slice at one point. -/
abbrev Coefficient := Form Space × ℝ × (Space →L[ℝ] ℝ)

/-- The small variables `D_x(g,n,p)` and `k` at one point. -/
abbrev Small := (Space →L[ℝ] Coefficient) × Form Space

/-- The coefficients with invertible `g`, `n ≠ 0` and `p(g⁻¹p) > 0`. -/
def regular : Set Coefficient :=
  {q | q.1.IsInvertible ∧ q.2.1 ≠ 0 ∧ 0 < q.2.2 (q.1.inverse q.2.2)}

private theorem inverse_smooth : ContDiffOn ℝ ∞ (fun q : Coefficient => q.1.inverse)
    {q | q.1.IsInvertible} := fun _ hq =>
  (hq.contDiffAt_map_inverse.comp _ contDiffAt_fst).contDiffWithinAt

theorem isOpen_regular : IsOpen regular := by
  have h₁ : IsOpen {q : Coefficient | q.1.IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage continuous_fst
  have h₂ : ContinuousOn (fun q : Coefficient => q.2.2 (q.1.inverse q.2.2))
      {q | q.1.IsInvertible} :=
    continuous_snd.snd.continuousOn.clm_apply
      (inverse_smooth.continuousOn.clm_apply continuous_snd.snd.continuousOn)
  have h₃ : regular = ({q | q.1.IsInvertible} ∩
      (fun q : Coefficient => q.2.2 (q.1.inverse q.2.2)) ⁻¹' Ioi 0) ∩ {q | q.2.1 ≠ 0} := by
    ext q
    simp only [regular,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioi]
    tauto
  rw [h₃]
  exact (h₂.isOpen_inter_preimage h₁ isOpen_Ioi).inter
    (isOpen_ne.preimage continuous_snd.fst)

/-! ### Functions of the coefficients -/

/-- The vector `g⁻¹p`. -/
def raised (q : Coefficient) : Space := q.1.inverse q.2.2

/-- The null lapse `b = (p(g⁻¹p))^{-1/2}`. -/
def nullLapse (q : Coefficient) : ℝ := q.2.2 (raised q) ^ (-(1/2) : ℝ)

/-- The unit normal `V = bg⁻¹p`. -/
def unit (q : Coefficient) : Space := nullLapse q • raised q

/-- The projection `Π = I - V ⊗ g(V,·)`. -/
def screen (q : Coefficient) : Space →L[ℝ] Space :=
  .id ℝ Space - (q.1 (unit q)).smulRight (unit q)

theorem smooth_metric : ContDiffOn ℝ ∞ (fun q : Coefficient => q.1.inverse) regular :=
  inverse_smooth.mono fun _ hq => hq.1

theorem smooth_raised : ContDiffOn ℝ ∞ raised regular :=
  smooth_metric.clm_apply contDiff_snd.snd.contDiffOn

theorem smooth_nullLapse : ContDiffOn ℝ ∞ nullLapse regular :=
  (contDiff_snd.snd.contDiffOn.clm_apply smooth_raised).rpow_const_of_ne fun _ hq => hq.2.2.ne'

theorem nullLapse_pos {q : Coefficient} (hq : q ∈ regular) : 0 < nullLapse q :=
  Real.rpow_pos_of_pos hq.2.2 _

theorem smooth_unit : ContDiffOn ℝ ∞ unit regular := smooth_nullLapse.smul smooth_raised

theorem smooth_screen : ContDiffOn ℝ ∞ screen regular :=
  contDiffOn_const.sub ((contDiff_fst.contDiffOn.clm_apply smooth_unit).smulRight smooth_unit)

/-- The outputs `(b,b⁻¹,nV,V,Π)` without derivatives. -/
def zeroth (q : Coefficient) : ℝ × ℝ × Space × Space × (Space →L[ℝ] Space) :=
  (nullLapse q,(nullLapse q)⁻¹,q.2.1 • unit q,unit q,screen q)

theorem smooth_zeroth : ContDiffOn ℝ ∞ zeroth regular :=
  smooth_nullLapse.prodMk ((smooth_nullLapse.inv fun _ hq => (nullLapse_pos hq).ne').prodMk
    ((contDiff_snd.fst.contDiffOn.smul smooth_unit).prodMk (smooth_unit.prodMk smooth_screen)))

/-! ### Functions of the coefficients and the small variables -/

/-- The differential `n⁻¹D_xn`. -/
def logLapse (w : Coefficient × Small) : Space →L[ℝ] ℝ :=
  w.1.2.1⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ (Space →L[ℝ] ℝ)).comp
    (.snd ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ)))).comp w.2.1

/-- The Christoffel coefficients `½g⁻¹(∂g+∂g-∂g)`. -/
def connection (w : Coefficient × Small) : Space →L[ℝ] Space →L[ℝ] Space :=
  (ContinuousLinearMap.compL ℝ Space (Space →L[ℝ] ℝ) Space w.1.1.inverse).comp
    (koszul ((ContinuousLinearMap.fst ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ))).comp w.2.1))

/-- The form `b(D_xp - p∘Γ) - k` before the projection of its slots. -/
def shape (w : Coefficient × Small) : Form Space :=
  nullLapse w.1 • (((ContinuousLinearMap.snd ℝ ℝ (Space →L[ℝ] ℝ)).comp
    (.snd ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ)))).comp w.2.1 -
      (ContinuousLinearMap.compL ℝ Space Space ℝ w.1.2.2).comp (connection w)) - w.2.2

/-- The second form `χ`. -/
def chi (w : Coefficient × Small) : Form Space :=
  (shape w).bilinearComp (screen w.1) (screen w.1)

/-- The torsion `ζ = (k(V,·) + b⁻¹D_xb)∘Π`. -/
def zeta (w : Coefficient × Small) : Space →L[ℝ] ℝ :=
  (w.2.2 (unit w.1) + (nullLapse w.1)⁻¹ • (fderiv ℝ nullLapse w.1).comp w.2.1).comp (screen w.1)

/-- The form `κ̄ = (k(V,·) - n⁻¹D_xn)∘Π`. -/
def kappaBar (w : Coefficient × Small) : Space →L[ℝ] ℝ :=
  (w.2.2 (unit w.1) - logLapse w).comp (screen w.1)

/-- The coefficient `d = k(V,V) - n⁻¹D_xn[V]`. -/
def defect (w : Coefficient × Small) : ℝ :=
  w.2.2 (unit w.1) (unit w.1) - logLapse w (unit w.1)

/-- The coefficient `ν = k(V,V) + n⁻¹D_xn[V]`. -/
def nu (w : Coefficient × Small) : ℝ :=
  w.2.2 (unit w.1) (unit w.1) + logLapse w (unit w.1)

/-- The trace `τ = g^{il}χ_{il}`. -/
def trace (w : Coefficient × Small) : ℝ := traceL (E := Space) (w.1.1.inverse.comp (chi w))

/-- The values of the first order fields `(Γ,χ,ζ,κ̄,d,ν,τ)`. -/
abbrev First := (Space →L[ℝ] Space →L[ℝ] Space) × Form Space × (Space →L[ℝ] ℝ) ×
  (Space →L[ℝ] ℝ) × ℝ × ℝ × ℝ

/-- The first order fields `(Γ,χ,ζ,κ̄,d,ν,τ)`. -/
def first (w : Coefficient × Small) : First :=
  (connection w,chi w,zeta w,kappaBar w,defect w,nu w,trace w)

section Smooth

private theorem at_first {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coefficient → F} (hf : ContDiffOn ℝ ∞ f regular) :
    ContDiffOn ℝ ∞ (fun w : Coefficient × Small => f w.1) (regular ×ˢ univ) :=
  hf.comp contDiffOn_fst fun _ hw => hw.1

private theorem jet_smooth : ContDiffOn ℝ ∞ (fun w : Coefficient × Small => w.2.1)
    (regular ×ˢ univ) := contDiff_snd.fst.contDiffOn

private theorem second_smooth : ContDiffOn ℝ ∞ (fun w : Coefficient × Small => w.2.2)
    (regular ×ˢ univ) := contDiff_snd.snd.contDiffOn

theorem smooth_logLapse : ContDiffOn ℝ ∞ logLapse (regular ×ˢ univ) :=
  (contDiff_fst.snd.fst.contDiffOn.inv fun _ hw => hw.1.2.1).smul
    (contDiffOn_const.clm_comp jet_smooth)

theorem smooth_connection : ContDiffOn ℝ ∞ connection (regular ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun w : Coefficient × Small => koszulL Space
      ((ContinuousLinearMap.fst ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ))).comp w.2.1))
      (regular ×ˢ univ) := contDiffOn_const.clm_apply (contDiffOn_const.clm_comp jet_smooth)
  exact contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v =>
    (at_first smooth_metric).clm_apply
      ((h.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

theorem smooth_shape : ContDiffOn ℝ ∞ shape (regular ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun w : Coefficient × Small =>
      (ContinuousLinearMap.compL ℝ Space Space ℝ w.1.2.2).comp (connection w))
      (regular ×ˢ univ) :=
    contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v =>
      contDiff_fst.snd.snd.contDiffOn.clm_apply
        ((smooth_connection.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact ((at_first smooth_nullLapse).smul
    ((contDiffOn_const.clm_comp jet_smooth).sub h)).sub second_smooth

theorem smooth_chi : ContDiffOn ℝ ∞ chi (regular ×ˢ univ) :=
  contDiffOn_clm_apply.mpr fun _ => contDiffOn_clm_apply.mpr fun _ =>
    (smooth_shape.clm_apply ((at_first smooth_screen).clm_apply contDiffOn_const)).clm_apply
      ((at_first smooth_screen).clm_apply contDiffOn_const)

theorem smooth_zeta : ContDiffOn ℝ ∞ zeta (regular ×ˢ univ) :=
  ((second_smooth.clm_apply (at_first smooth_unit)).add
    (((at_first smooth_nullLapse).inv fun _ hw => (nullLapse_pos hw.1).ne').smul
      ((at_first (smooth_nullLapse.fderiv_of_isOpen isOpen_regular (by simp))).clm_comp
        jet_smooth))).clm_comp (at_first smooth_screen)

theorem smooth_first : ContDiffOn ℝ ∞ first (regular ×ˢ univ) := by
  have hV := at_first smooth_unit
  have h₁ := (second_smooth.clm_apply hV).clm_apply hV
  have h₂ := smooth_logLapse.clm_apply hV
  exact smooth_connection.prodMk (smooth_chi.prodMk (smooth_zeta.prodMk
    ((((second_smooth.clm_apply hV).sub smooth_logLapse).clm_comp (at_first smooth_screen)).prodMk
      ((h₁.sub h₂).prodMk ((h₁.add h₂).prodMk
        ((traceL (E := Space)).contDiff.comp_contDiffOn
          ((at_first smooth_metric).clm_comp smooth_chi)))))))

end Smooth

/-- The first order fields vanish for zero small variables. -/
theorem first_zero (q : Coefficient) : first (q,0) = 0 := by
  have hl : logLapse (q,0) = 0 := by
    change q.2.1⁻¹ • ContinuousLinearMap.comp _ (0 : Space →L[ℝ] Coefficient) = 0
    rw [ContinuousLinearMap.comp_zero,smul_zero]
  have hk : koszul ((ContinuousLinearMap.fst ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ))).comp
      (0 : Space →L[ℝ] Coefficient)) = 0 := by
    rw [ContinuousLinearMap.comp_zero,← koszulL_apply,map_zero]
  have hc : connection (q,0) = 0 := by
    change ContinuousLinearMap.comp _ (koszul (ContinuousLinearMap.comp _
      (0 : Space →L[ℝ] Coefficient))) = 0
    rw [hk,ContinuousLinearMap.comp_zero]
  have hs : shape (q,0) = 0 := by
    change nullLapse q • (ContinuousLinearMap.comp _ (0 : Space →L[ℝ] Coefficient) -
      ContinuousLinearMap.comp _ (connection (q,0))) - (0 : Form Space) = 0
    rw [hc,ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero,sub_self,smul_zero]
    exact sub_zero _
  have hχ : chi (q,0) = 0 := by
    rw [chi,hs]
    exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  have hζ : zeta (q,0) = 0 := by
    change ((0 : Form Space) (unit q) + (nullLapse q)⁻¹ • ContinuousLinearMap.comp _
      (0 : Space →L[ℝ] Coefficient)).comp _ = 0
    rw [ContinuousLinearMap.comp_zero,smul_zero,add_zero,zero_apply,ContinuousLinearMap.zero_comp]
  have hU : kappaBar (q,0) = 0 := by
    change ((0 : Form Space) (unit q) - logLapse (q,0)).comp _ = 0
    rw [hl,zero_apply,sub_zero,ContinuousLinearMap.zero_comp]
  have hd : defect (q,0) = 0 := by
    change (0 : Form Space) (unit q) (unit q) - logLapse (q,0) (unit q) = 0
    rw [hl,zero_apply,zero_apply,sub_zero]
  have hn : nu (q,0) = 0 := by
    change (0 : Form Space) (unit q) (unit q) + logLapse (q,0) (unit q) = 0
    rw [hl,zero_apply,zero_apply,add_zero]
  have ht : trace (q,0) = 0 := by rw [trace,hχ,ContinuousLinearMap.comp_zero,map_zero]
  rw [first,hc,hχ,hζ,hU,hd,hn,ht]
  rfl

/-! ### The range of the coefficients -/

/-- The coefficients with `Λ⁻¹I ≤ g ≤ ΛI`, `1/2 ≤ n ≤ 1` and `1/2 ≤ |p| ≤ 3/2`. -/
def range (Λ : ℝ) : Set Coefficient :=
  {q | (∀ v w, q.1 v w = q.1 w v) ∧ (∀ v, Λ⁻¹ * ‖v‖^2 ≤ q.1 v v ∧ q.1 v v ≤ Λ * ‖v‖^2) ∧
    q.2.1 ∈ Icc (1/2:ℝ) 1 ∧ ‖q.2.2‖ ∈ Icc (1/2:ℝ) (3/2)}

variable {Λ : ℝ}

theorem range_regular (h : 1 ≤ Λ) : range Λ ⊆ regular := fun q hq => by
  obtain ⟨hs,hc,hn,hp⟩ := hq
  have hΛ : 0 < Λ⁻¹ := inv_pos.mpr (one_pos.trans_le h)
  have h₀ (v : Space) (hv : v ≠ 0) : 0 < q.1 v v :=
    (mul_pos hΛ (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hc v).1
  have hi : q.1.IsInvertible := by
    refine Chart.Form.invertible_of_injective ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
    by_contra hn
    refine (h₀ v hn).ne' ?_
    rw [hv]
    rfl
  refine ⟨hi,(lt_of_lt_of_le (by norm_num) hn.1).ne',?_⟩
  have he : q.1 (q.1.inverse q.2.2) = q.2.2 := hi.self_apply_inverse _
  have hr : q.1.inverse q.2.2 ≠ 0 := fun hr => by
    rw [hr,map_zero] at he
    rw [← he,norm_zero] at hp
    exact absurd hp.1 (by norm_num)
  have hq := h₀ _ hr
  rwa [he] at hq

/-- The norm of a metric in the range is at most `Λ`. -/
theorem range_norm (h : 1 ≤ Λ) {q : Coefficient} (hq : q ∈ range Λ) : ‖q.1‖ ≤ Λ := by
  obtain ⟨hs,hc,-⟩ := hq
  have hΛ : 0 ≤ Λ := zero_le_one.trans h
  have h₀ (v : Space) : 0 ≤ q.1.toBilinForm v v :=
    (mul_nonneg (inv_nonneg.mpr hΛ) (sq_nonneg ‖v‖)).trans (hc v).1
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hΛ fun v w => ?_
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have hs' := LinearMap.BilinForm.apply_sq_le_of_symm q.1.toBilinForm h₀ ⟨hs⟩ v w
  calc (q.1 v w)^2 ≤ q.1 v v * q.1 w w := hs'
    _ ≤ (Λ * ‖v‖^2) * (Λ * ‖w‖^2) := mul_le_mul (hc v).2 (hc w).2 (h₀ w) (by positivity)
    _ = (Λ * ‖v‖ * ‖w‖)^2 := by ring

theorem range_compact (h : 1 ≤ Λ) : IsCompact (range Λ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h₁ (v w : Space) : Continuous fun q : Coefficient => q.1 v w :=
      (continuous_fst.clm_apply continuous_const).clm_apply continuous_const
    have a₁ : IsClosed {q : Coefficient | ∀ v w, q.1 v w = q.1 w v} := by
      rw [setOf_forall]
      refine isClosed_iInter fun v => ?_
      rw [setOf_forall]
      exact isClosed_iInter fun w => isClosed_eq (h₁ v w) (h₁ w v)
    have a₂ : IsClosed {q : Coefficient | ∀ v, Λ⁻¹ * ‖v‖^2 ≤ q.1 v v ∧ q.1 v v ≤ Λ * ‖v‖^2} := by
      rw [setOf_forall]
      exact isClosed_iInter fun v => (isClosed_le continuous_const (h₁ v v)).inter
        (isClosed_le (h₁ v v) continuous_const)
    exact a₁.inter (a₂.inter ((isClosed_Icc.preimage continuous_snd.fst).inter
      (isClosed_Icc.preimage continuous_snd.snd.norm)))
  · refine (Metric.isBounded_closedBall (x := (0:Coefficient)) (r := Λ + 2)).subset fun q hq => ?_
    rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
    have h₁ := range_norm h hq
    obtain ⟨-,-,hn,hp⟩ := hq
    refine max_le (by linarith) (max_le ?_ (by linarith [hp.2]))
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hn.1],by linarith [hn.2]⟩

/-- **The constants of the pointwise estimate.** Over the range of the coefficients all outputs
without derivatives are bounded with their derivatives. The first order fields are bounded by a
multiple of the small variables, and their derivatives are bounded. -/
theorem exists_bounds (h : 1 ≤ Λ) (M : ℝ) : ∃ C, 1 ≤ C ∧ ∀ q ∈ range Λ,
    ‖zeroth q‖ ≤ C ∧ ‖fderiv ℝ zeroth q‖ ≤ C ∧ ∀ ξ : Small, ‖ξ‖ ≤ M →
      ‖first (q,ξ)‖ ≤ C * ‖ξ‖ ∧ ‖fderiv ℝ first (q,ξ)‖ ≤ C := by
  have hK := range_compact h
  have hs := range_regular h
  obtain ⟨C₁,h₁⟩ := hK.exists_bound_of_continuousOn (smooth_zeroth.continuousOn.mono hs)
  obtain ⟨C₂,h₂⟩ := hK.exists_bound_of_continuousOn
    ((smooth_zeroth.continuousOn_fderiv_of_isOpen isOpen_regular (by simp)).mono hs)
  obtain ⟨C₃,-,h₃⟩ := small_bound isOpen_regular hK hs smooth_first (fun q _ => first_zero q) M
  have hC₁ : C₁ ≤ max 1 (max C₁ (max C₂ C₃)) := le_max_of_le_right (le_max_left _ _)
  have hC₂ : C₂ ≤ max 1 (max C₁ (max C₂ C₃)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC₃ : C₃ ≤ max 1 (max C₁ (max C₂ C₃)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  exact ⟨max 1 (max C₁ (max C₂ C₃)),le_max_left _ _,fun q hq =>
    ⟨(h₁ q hq).trans hC₁,(h₂ q hq).trans hC₂,fun ξ hξ =>
      ⟨(h₃ q hq ξ hξ).1.trans (mul_le_mul_of_nonneg_right hC₃ (norm_nonneg _)),
        (h₃ q hq ξ hξ).2.trans hC₃⟩⟩⟩

end Curvature.Strategy.Provisional.ScreenJets
