import Curvature.Optical.MassiveShear.Setting
import Curvature.Optical.MassiveShear.Symbols.Slab
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# The slice metric as a symbol

For `st:fd116-1:coefficients`. By the exterior bounds `g - I` has order `1/2` and `k` has order
`3/2`. The metric is uniformly comparable to the Euclidean one, so its inverse is a smooth function
of an array with values in a compact set. The Christoffel coefficients have order `3/2`.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open _root_.Curvature.Chart (Form Lin koszul koszul_apply christoffel)
open Sharp (X)
open Slab (side)

section Inverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The invertible maps between complete spaces form an open set. -/
theorem isOpen_invertible {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] : IsOpen {A : E →L[ℝ] F | A.IsInvertible} := ContinuousLinearEquiv.isOpen

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_inverse {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E)
      {A | A.IsInvertible} := fun _ hA => hA.contDiffAt_map_inverse.contDiffWithinAt

/-- Forms which are bounded and bounded below. -/
def Pinched (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : ℝ) : Set (Form E) :=
  {A | ‖A‖ ≤ Λ ∧ ∀ w, Λ⁻¹ * ‖w‖^2 ≤ A w w}

theorem pinched_compact (Λ : ℝ) : IsCompact (Pinched E Λ) := by
  have : ProperSpace (Form E) := FiniteDimensional.proper_real _
  refine (isCompact_closedBall (0 : Form E) Λ).of_isClosed_subset ?_
    fun A hA => mem_closedBall_zero_iff.mpr hA.1
  have hc : IsClosed {A : Form E | ∀ w, Λ⁻¹ * ‖w‖^2 ≤ A w w} := by
    rw [setOf_forall]
    exact isClosed_iInter fun w => isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w).continuous)
  exact (isClosed_le continuous_norm continuous_const).inter hc

theorem pinched_invertible {Λ : ℝ} (hΛ : 0 < Λ) : Pinched E Λ ⊆ {A | A.IsInvertible} := by
  intro A hA
  refine Form.invertible_of_injective fun u v huv => ?_
  have h₁ : A (u - v) (u - v) = 0 := by
    rw [map_sub A,huv,sub_self]
    rfl
  have h₂ := hA.2 (u - v)
  rw [h₁] at h₂
  have h₃ : ‖u - v‖^2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h₂ hΛ.le
    rwa [mul_inv_cancel_left₀ hΛ.ne',mul_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h₃ (sq_nonneg _))))

/-- The right hand side of the Koszul formula is linear in the differential. -/
def koszulL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Lin (Lin E (Form E)) (Lin E (Form E)) :=
  LinearMap.toContinuousLinearMap {
    toFun := koszul
    map_add' d d' := by
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => ?_
      simp only [add_apply,koszul_apply]
      ring
    map_smul' c d := by
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => ?_
      simp only [smul_apply,koszul_apply,RingHom.id_apply,smul_eq_mul]
      ring }

theorem christoffel_eq (g : E → Form E) (x : E) : christoffel g x =
    (ContinuousLinearMap.compL ℝ E (Lin E ℝ) E (g x).inverse).comp (koszulL E (fderiv ℝ g x)) :=
  rfl

end Inverse

namespace Geometry

variable {S : ℝ} (G : Geometry S)

/-- The box of the slab with the angles of a window. -/
def box (Ω : Window) : Box := ⟨Ω,S,G.pos⟩

/-- The slice metric at the points of the box. -/
def metricA (z : ℝ × Space × X) : Form Space := G.slab.slice (z.1,z.2.1)

/-- The second form of the slices at the points of the box. -/
def secondA (z : ℝ × Space × X) : Form Space := G.slab.k (z.1,z.2.1)

/-- The spatial Christoffel coefficients at the points of the box. -/
def christoffelA (z : ℝ × Space × X) : Space →L[ℝ] Space →L[ℝ] Space :=
  christoffel (G.metric z.1) z.2.1

theorem slice_contDiffOn : ContDiffOn ℝ ∞ G.slab.slice (Icc 0 S ×ˢ univ) :=
  G.metric_smooth.smooth

theorem second_contDiffOn : ContDiffOn ℝ ∞ G.slab.k (Icc 0 S ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Icc G.pos).prod uniqueDiffOn_univ
  have hn : ContDiffOn ℝ ∞ G.slab.n (Icc 0 S ×ˢ univ) := fun p hp =>
    G.slab.lapse_smoothWithin hp.1
  have hd : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ G.slab.slice (Icc 0 S ×ˢ univ) p (1,0))
      (Icc 0 S ×ˢ univ) :=
    (G.slice_contDiffOn.fderivWithin hu (by simp)).clm_apply contDiffOn_const
  have hs : ContDiffOn ℝ ∞ (fun p => -((2 * G.slab.n p)⁻¹ •
      fderivWithin ℝ G.slab.slice (Icc 0 S ×ˢ univ) p (1,0))) (Icc 0 S ×ˢ univ) :=
    (((contDiffOn_const.mul hn).inv fun p hp =>
      (mul_pos two_pos (G.slab.positive p.1 hp.1 p.2)).ne').smul hd).neg
  refine hs.congr fun p hp => ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [G.slab.second_eq hp.1]
  have h₁ := ((G.slice_contDiffOn.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have h₂ : HasDerivWithinAt (fun s : ℝ => (s,p.2)) ((1:ℝ),(0:Space)) (Icc 0 S) p.1 :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have h₃ : HasDerivWithinAt (fun s : ℝ => G.slab.slice (s,p.2))
      (fderivWithin ℝ G.slab.slice (Icc 0 S ×ˢ univ) p (1,0)) (Icc 0 S) p.1 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (x := p.1) (l := G.slab.slice) h₁ h₂
      fun s hs => ⟨hs,mem_univ _⟩
  have h₄ := (h₃.clm_apply (hasDerivWithinAt_const _ _ u)).clm_apply
    (hasDerivWithinAt_const _ _ v)
  simp only [map_zero,add_zero] at h₄
  exact congrArg (fun a : ℝ => -((2 * G.slab.n p)⁻¹ * a))
    (h₄.derivWithin (uniqueDiffOn_Icc G.pos p.1 hp.1))

variable {G} (h : G.Exterior) (Ω : Window)
include h

private theorem metric_decay (n : ℕ) : ∃ C ρ : ℝ, ∀ (t : Icc 0 S) (x : Space), ρ ≤ ‖x‖ →
    ‖iteratedFDeriv ℝ n (fun y => G.slab.slice (t.val,y) - innerForm Space) x‖ ≤
      C * weight x ^ (-(1/2 + n : ℝ)) := by
  obtain ⟨C,hC⟩ := h.metric n
  obtain ⟨C',ρ,-,hC'⟩ := dyadic_weight (s := 1/2 + n) (by positivity) (ι := Icc 0 S)
    (a := fun t x => ‖iteratedFDeriv ℝ n (fun y => G.slab.slice (t.val,y) - innerForm Space) x‖)
    ⟨C,hC.mono fun i hi t x h₁ h₂ => (le_add_of_nonneg_right (by positivity)).trans
      ((hi t t.2 x h₁ h₂).trans_eq (by rw [neg_add']))⟩
  exact ⟨C',ρ,hC'⟩

private theorem second_decay (n : ℕ) : ∃ C ρ : ℝ, ∀ (t : Icc 0 S) (x : Space), ρ ≤ ‖x‖ →
    ‖iteratedFDeriv ℝ n (fun y => G.slab.k (t.val,y)) x‖ ≤
      C * weight x ^ (-(3/2 + n : ℝ)) := by
  obtain ⟨C,hC⟩ := h.metric n
  have key : ∀ᶠ i : ℕ in atTop, ∀ (t : Icc 0 S) (x : Space), 2^i ≤ ‖x‖ → ‖x‖ ≤ 2*2^i →
      ‖iteratedFDeriv ℝ n (fun y => G.slab.k (t.val,y)) x‖ ≤
        C * ((2:ℝ)^i)^(-(3/2 + n : ℝ)) := by
    refine hC.mono fun i hi t x h₁ h₂ => ?_
    have hp : (0:ℝ) < 2^i := by positivity
    have h₃ := (le_add_of_nonneg_left (norm_nonneg _)).trans (hi t t.2 x h₁ h₂)
    rw [mul_comm] at h₃
    refine ((le_div_iff₀ hp).mpr h₃).trans_eq ?_
    rw [mul_div_assoc,← Real.rpow_sub_one hp.ne']
    congr 2
    ring
  obtain ⟨C',ρ,-,hC'⟩ := dyadic_weight (s := 3/2 + n) (by positivity) ⟨C,key⟩
  exact ⟨C',ρ,hC'⟩

/-- `g - I` has order `1/2`. -/
theorem Exterior.metric_sub : Symbol (G.box Ω) (1/2) fun z => G.metricA z - innerForm Space := by
  have hs : ContDiffOn ℝ ∞ (fun p => G.slab.slice p - innerForm Space) (Icc 0 S ×ˢ univ) :=
    G.slice_contDiffOn.sub contDiffOn_const
  exact ⟨hs.comp (contDiffOn_fst.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
    fun z hz => ⟨hz.1,trivial⟩,
    order_spatial isCompact_Icc (uniqueDiffOn_Icc G.pos) hs (metric_decay h)⟩

/-- `k` has order `3/2`. -/
theorem Exterior.second : Symbol (G.box Ω) (3/2) G.secondA :=
  ⟨G.second_contDiffOn.comp (contDiffOn_fst.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
    fun _ hz => ⟨hz.1,trivial⟩,
    order_spatial isCompact_Icc (uniqueDiffOn_Icc G.pos) G.second_contDiffOn (second_decay h)⟩

theorem Exterior.metric_zero : Symbol (G.box Ω) 0 G.metricA :=
  (h.metric_sub Ω).of_sub (by norm_num) (Symbol.constant _)

/-- The values of the metric lie in a compact set of positive forms. -/
theorem Exterior.pinched : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ t ∈ Icc 0 S, ∀ x : Space,
    G.slab.slice (t,x) ∈ Pinched Space Λ := by
  obtain ⟨Λ,h₁,hΛ⟩ := G.comparable h
  refine ⟨Λ,h₁,fun t ht x => ⟨?_,fun w => (hΛ t ht x w).1⟩⟩
  have hp : 0 < Λ := one_pos.trans_le h₁
  have hsym := (G.slab.riemannian t ht).symm x
  have hpos (w : Space) : 0 ≤ G.metric t x w w :=
    (mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _)).trans (hΛ t ht x w).1
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hp.le fun u v => ?_
  have hc : (G.metric t x u v)^2 ≤ (Λ * ‖u‖ * ‖v‖)^2 := by
    have h₂ := (LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
      (G.metric t x).toBilinForm hpos u v)
    have h₃ : G.metric t x v u = G.metric t x u v := hsym v u
    have h₄ : G.metric t x u v * G.metric t x u v ≤ G.metric t x u u * G.metric t x v v := by
      have h₅ : G.metric t x u v * G.metric t x v u ≤ G.metric t x u u * G.metric t x v v := h₂
      rwa [h₃] at h₅
    have h₅ := mul_le_mul (hΛ t ht x u).2 (hΛ t ht x v).2 (hpos v) (by positivity)
    calc (G.metric t x u v)^2 = G.metric t x u v * G.metric t x u v := sq _
      _ ≤ _ := h₄.trans h₅
      _ = _ := by ring
  exact abs_le_of_sq_le_sq hc (by positivity)

/-- The inverse metric has order zero and differs from the Euclidean one by order `1/2`. -/
theorem Exterior.inverse_sub : Symbol (G.box Ω) (1/2)
    fun z => (G.metricA z).inverse - (innerForm Space).inverse := by
  obtain ⟨Λ,h₁,hΛ⟩ := h.pinched
  have hp : 0 < Λ := one_pos.trans_le h₁
  refine Symbol.comp_sub (f := ContinuousLinearMap.inverse) isOpen_invertible
    (pinched_compact Λ) (pinched_invertible hp) contDiffOn_inverse (h.metric_zero Ω)
    (Symbol.constant _) (fun _ hz => hΛ _ hz.1 _) (fun _ _ => ?_) (h.metric_sub Ω)
  refine ⟨?_,fun w => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ hp.le fun u v => ?_
    exact (norm_inner_le_norm u v).trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) h₁)
  · change Λ⁻¹ * ‖w‖^2 ≤ ⟪w,w⟫
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ h₁)

theorem Exterior.inverse_zero : Symbol (G.box Ω) 0 fun z => (G.metricA z).inverse :=
  (h.inverse_sub Ω).of_sub (by norm_num) (Symbol.constant _)

/-- The differential of the metric has order `3/2`. -/
theorem Exterior.metric_deriv : Symbol (G.box Ω) (3/2) (sx G.metricA) := by
  refine ((h.metric_sub Ω).dx.cast (by norm_num)).congr fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_position (h.metric_zero Ω).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (h.metric_sub Ω).smooth hz.1 z.2.1 hz.2.2
  exact (h₁.sub_const _).unique h₂

theorem christoffelA_eq {z : ℝ × Space × X} (hz : z ∈ (G.box Ω).dom) : G.christoffelA z =
    (ContinuousLinearMap.compL ℝ Space (Space →L[ℝ] ℝ) Space (G.metricA z).inverse).comp
      (koszulL Space (sx G.metricA z)) := by
  have h₁ := Symbol.hasFDerivAt_position (h.metric_zero Ω).smooth hz.1 z.2.1 hz.2.2
  rw [christoffelA,christoffel_eq]
  have h₂ : fderiv ℝ (G.metric z.1) z.2.1 = sx G.metricA z := h₁.fderiv
  rw [h₂]
  rfl

/-- The spatial Christoffel coefficients have order `3/2`. -/
theorem Exterior.christoffel : Symbol (G.box Ω) (3/2) G.christoffelA := by
  have h₁ := ((h.inverse_zero Ω).post (ContinuousLinearMap.compL ℝ Space (Space →L[ℝ] ℝ)
    Space)).clm_comp ((h.metric_deriv Ω).post (koszulL Space))
  exact (h₁.cast (by norm_num)).congr fun z hz => christoffelA_eq h Ω hz

end Geometry
end Curvature.Optical.MassiveShear
