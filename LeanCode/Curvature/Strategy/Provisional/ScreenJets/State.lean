import Curvature.Parabolic.Graph.CoefficientMap.Words
import Curvature.Strategy.Provisional.CapEvolution
import Curvature.Strategy.Provisional.JetFields
import Curvature.Strategy.Provisional.Rays
import Curvature.Strategy.Provisional.ScreenJets.Model

/-!
# The coefficients of a transported datum on a slice

For Lemma `st:fd152-3:screen-jets`. At a fixed time, sign and angle the coefficients `(g,n,p)`,
their spatial differential and `k` are smooth functions on the slice. At every point they are bounded by
the Cartesian arrays: `|D_x(g,n,p)| + |k|` and the differential of these variables are at most a
numerical multiple of `Σ_{l=1}^2|D_x^l(g,n,p)| + Σ_{l=0}^1|D_x^lk|`.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Chart (Form)
open Coarea (ExtendsAt)
open Dispersive.Rays (TransportedDatum)
open Initial.Cap (ordered entry_le)
open Parabolic.Graph.Coefficient (directional_post)
open Optical.BoundaryOptics (Input JetInput slab)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (slice_invertible)
open Sobolev (axis directional)
open Weighted (StringIndex directions)

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (t : ℝ)

/-- The coefficients `(g,n,p)` on a slice. -/
def coefficients (x : Space) : Coefficient :=
  (T.slab.slice (t,x),T.slab.n (t,x),T.momentum σ (t,x) θ)

/-- The coefficients with their spatial differential and the second form. -/
def state (x : Space) : Coefficient × Small :=
  (coefficients T σ θ t x,fderiv ℝ (coefficients T σ θ t) x,T.slab.k (t,x))

/-- The fields without derivatives. -/
theorem zeroth_eq (x : Space) : zeroth (coefficients T σ θ t x) =
    (T.b σ (t,x) θ,(T.b σ (t,x) θ)⁻¹,rayVelocity T σ θ (t,x),T.V σ (t,x) θ,T.proj σ (t,x) θ) := rfl

variable {T σ θ t} (ht : t ∈ Icc 0 S)
include ht

theorem coefficients_regular (x : Space) : coefficients T σ θ t x ∈ regular :=
  ⟨slice_invertible (D := T.slab) (p := (t,x)) ht,(T.slab.positive t ht x).ne',
    T.raised_pos (p := (t,x)) ht⟩

theorem coefficients_smooth : ContDiff ℝ ∞ (coefficients T σ θ t) := by
  refine ((slab_slice_smooth T).spatial ht).prodMk (((slab_lapse_smooth T).spatial ht).prodMk ?_)
  exact (contDiff_const.mul (T.slice_smooth (p := (t,(0:Space))) ht)).fderiv_right (by simp)

omit ht in
/-- The momentum has the length of its column. -/
theorem momentum_norm (x : Space) : ‖T.momentum σ (t,x) θ‖ = ‖column T σ θ t x‖ := by
  have h : T.momentum σ (t,x) θ = innerSL ℝ (column T σ θ t x) :=
    ContinuousLinearMap.ext fun w => column_inner T σ θ t x w
  rw [h,innerSL_apply_norm]

/-- The hypotheses at one point place the coefficients in the compact range. -/
theorem coefficients_range {Λ : ℝ} {x : Space} (hn : T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1)
    (hg : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2)
    (hp : ‖column T σ θ t x‖ ∈ Icc (1/2:ℝ) (3/2)) : coefficients T σ θ t x ∈ range Λ :=
  ⟨(T.slab.riemannian t ht).symm x,hg,hn,
    (momentum_norm (T := T) (σ := σ) (θ := θ) (t := t) x).symm ▸ hp⟩

omit ht in
/-- A field with smooth local extensions on the closed slab is smooth on its slices. -/
theorem slice_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}
    (hf : ∀ z ∈ slab S, ExtendsAt ∞ (slab S) z f) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ fun x : Space => f (t,x) := contDiff_iff_contDiffAt.mpr fun x => by
  have hz : ((t,x) : Event) ∈ slab S := Optical.ClosedData.mem (p := (t,x)) ht
  exact contDiffWithinAt_univ.mp (((hf _ hz).regular hz).comp x
    (contDiff_const.prodMk contDiff_id).contDiffAt.contDiffWithinAt
      fun y _ => Optical.ClosedData.mem (p := (t,y)) ht)

theorem second_smooth : ContDiff ℝ ∞ fun x : Space => T.slab.k (t,x) := by
  let σ : Sign := Optical.NormalData.plus
  obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let I := (seedVacuum T σ).input (seedArgument σ θ)
  have H : JetInput (T.phase σ) θ I := seedVacuum_jet T σ θ
  have h := slice_contDiff (fun z hz => I.k_ext hz) ht
  have he : (fun x : Space => T.slab.k (t,x)) = fun x => I.k (t,x) := funext fun x =>
    (I.k_slab T.slab H.times H.lapse H.metric (Optical.ClosedData.mem (p := (t,x)) ht)).symm
  rwa [he]

theorem state_smooth : ContDiff ℝ ∞ (state T σ θ t) :=
  (coefficients_smooth ht).prodMk (((coefficients_smooth ht).fderiv_right (by simp)).prodMk
    (second_smooth ht))

/-! ### Cartesian arrays -/

section Arrays
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F} {x : Space} {B : ℝ}

omit ht

theorem norm_le_axes (L : Space →L[ℝ] F) : ‖L‖ ≤ ∑ i, ‖L (axis i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul,norm_smul,mul_comm,EuclideanSpace.basisFun_apply]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) (norm_nonneg _)

/-- The differential is bounded by the partials. -/
theorem fderiv_le (h : ∀ a : StringIndex 1, ‖directional (directions a) f x‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ 3 * B := by
  refine (norm_le_axes _).trans ((Finset.sum_le_sum (g := fun _ => B) fun i _ => ?_).trans_eq
    (by simp))
  exact h fun _ => i

/-- The second differential is bounded by the partials of order two. -/
theorem fderiv₂_le (hf : ContDiff ℝ ∞ f)
    (h : ∀ a : StringIndex 2, ‖directional (directions a) f x‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 9 * B := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hi (i : Fin 3) : ‖fderiv ℝ (fderiv ℝ f) x (axis i)‖ ≤ 3 * B := by
    refine (norm_le_axes _).trans ((Finset.sum_le_sum (g := fun _ => B) fun j _ => ?_).trans_eq
      (by simp))
    have h₁ := h ![i,j]
    have h₂ : directional (directions ![i,j]) f x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
      change fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i) = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rwa [h₂] at h₁
  refine (norm_le_axes _).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

/-- The Cartesian arrays of the coefficients. -/
def arrays : Coefficient →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space where
  toFun q := (entries q.1,q.2.1,WithLp.toLp 2 fun i => q.2.2 (axis i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem arrays_injective : Function.Injective arrays := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i : Fin 3) : b i = axis i := by
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rfl
  have h₁ (i j : Fin 3) : q.1 (axis i) (axis j) = 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space => z.1 (i,j)) hq
  have h₂ : q.2.1 = 0 := congrArg (fun z => z.2.1) hq
  have h₃ (i : Fin 3) : q.2.2 (axis i) = 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space => z.2.2 i) hq
  refine Prod.ext ?_ (Prod.ext h₂ ?_)
  · refine ContinuousLinearMap.coe_injective (b.ext fun i => ContinuousLinearMap.coe_injective
      (b.ext fun j => ?_))
    change q.1 (b i) (b j) = 0
    rw [hb,hb,h₁]
  · refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
    change q.2.2 (b i) = 0
    rw [hb,h₃]

/-- The coefficients are a linear image of their arrays. -/
theorem exists_reconstruct : ∃ R : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space →L[ℝ] Coefficient,
    ∀ q, R (arrays q) = q := by
  obtain ⟨g,hg⟩ := arrays.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr arrays_injective)
  exact ⟨LinearMap.toContinuousLinearMap g,fun q => DFunLike.congr_fun hg q⟩

end Arrays

omit ht in
private theorem directional_triple {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Space → F × G × H} (hf : ContDiff ℝ ∞ f) (l : List Space) (x : Space) :
    ‖directional l f x‖ ≤ ‖directional l (fun y => (f y).1) x‖ +
      ‖directional l (fun y => (f y).2.1) x‖ + ‖directional l (fun y => (f y).2.2) x‖ := by
  have h₁ := congrFun (directional_post (.fst ℝ F (G × H)) hf l) x
  have h₂ := congrFun (directional_post ((ContinuousLinearMap.fst ℝ G H).comp
    (.snd ℝ F (G × H))) hf l) x
  have h₃ := congrFun (directional_post ((ContinuousLinearMap.snd ℝ G H).comp
    (.snd ℝ F (G × H))) hf l) x
  have e₁ : (directional l f x).1 = directional l (fun y => (f y).1) x := h₁.symm
  have e₂ : (directional l f x).2.1 = directional l (fun y => (f y).2.1) x := h₂.symm
  have e₃ : (directional l f x).2.2 = directional l (fun y => (f y).2.2) x := h₃.symm
  rw [← e₁,← e₂,← e₃,Prod.norm_def,Prod.norm_def]
  have a := norm_nonneg (directional l f x).1
  have b := norm_nonneg (directional l f x).2.1
  have c := norm_nonneg (directional l f x).2.2
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

omit ht in
/-- The partials of the coefficients are bounded by the sums `|D_x^l(g,n,p)|`. -/
private theorem coefficients_term {R : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space →L[ℝ]
    Coefficient} (hR : ∀ q, R (arrays q) = q) (ht : t ∈ Icc 0 S) (x : Space) {l : ℕ}
    (a : StringIndex l) : ‖directional (directions a) (coefficients T σ θ t) x‖ ≤
      ‖R‖ * jet T σ θ t x l := by
  let A : Coefficient →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space :=
    LinearMap.toContinuousLinearMap arrays
  have hs : ContDiff ℝ ∞ (A ∘ coefficients T σ θ t) :=
    A.contDiff.comp (coefficients_smooth ht)
  have he : coefficients T σ θ t = R ∘ (A ∘ coefficients T σ θ t) :=
    funext fun y => (hR _).symm
  rw [he,directional_post R hs]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (directional_triple hs _ x).trans ?_
  exact add_le_add (add_le_add (entry_le (metricEntries T t) x a)
    (entry_le (fun y => T.slab.n (t,y)) x a)) (entry_le (column T σ θ t) x a)

omit ht in
private theorem second_term {R : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space →L[ℝ]
    Coefficient} (hR : ∀ q, R (arrays q) = q) (ht : t ∈ Icc 0 S) (x : Space) {l : ℕ}
    (a : StringIndex l) : ‖directional (directions a) (fun y : Space => T.slab.k (t,y)) x‖ ≤
      ‖R‖ * ‖ordered l (secondEntries T t) x‖ := by
  let A : Coefficient →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ × Space :=
    LinearMap.toContinuousLinearMap arrays
  let E : Form Space →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (A.comp (.inl ℝ (Form Space) _))
  let L : EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ] Form Space :=
    (ContinuousLinearMap.fst ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ))).comp
      (R.comp (.inl ℝ _ (ℝ × Space)))
  have hL (F : Form Space) : L (E F) = F := by
    have h : arrays (F,0,0) = (E F,0,0) := Prod.ext rfl (Prod.ext rfl (by
      ext i
      rfl))
    change (R (E F,0,0)).1 = F
    rw [← h,hR]
  have hs : ContDiff ℝ ∞ (secondEntries T t) := E.contDiff.comp (second_smooth ht)
  have he : (fun y : Space => T.slab.k (t,y)) = L ∘ secondEntries T t :=
    funext fun y => (hL _).symm
  rw [he,directional_post L hs]
  refine (L.le_opNorm _).trans (mul_le_mul ?_ (entry_le _ x a) (norm_nonneg _) (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine (norm_fst_le (R (u,0))).trans ((R.le_opNorm _).trans_eq ?_)
  rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg u)]

omit ht in
private theorem triple_le {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Space → F} {g : Space → G} {h : Space → H} {x : Space} {B : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (h₁ : ‖fderiv ℝ f x‖ ≤ B) (h₂ : ‖fderiv ℝ g x‖ ≤ B) (h₃ : ‖fderiv ℝ h x‖ ≤ B) :
    ‖fderiv ℝ (fun y => (f y,g y,h y)) x‖ ≤ B := by
  rw [(hf.hasFDerivAt.prodMk (hg.hasFDerivAt.prodMk hh.hasFDerivAt)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h₁) fun u => ?_
  exact max_le (ContinuousLinearMap.le_of_opNorm_le _ h₁ u)
    (max_le (ContinuousLinearMap.le_of_opNorm_le _ h₂ u)
      (ContinuousLinearMap.le_of_opNorm_le _ h₃ u))

private theorem state_le {x : Space} {B : ℝ} (h₁ : ‖fderiv ℝ (coefficients T σ θ t) x‖ ≤ B)
    (h₂ : ‖fderiv ℝ (fderiv ℝ (coefficients T σ θ t)) x‖ ≤ B)
    (h₃ : ‖fderiv ℝ (fun y : Space => T.slab.k (t,y)) x‖ ≤ B) :
    ‖fderiv ℝ (state T σ θ t) x‖ ≤ B := by
  have hs := coefficients_smooth (T := T) (σ := σ) (θ := θ) ht
  have d₁ := hs.differentiable (by simp) x
  have d₂ := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have d₃ := (second_smooth (T := T) ht).differentiable (by simp) x
  exact triple_le d₁ d₂ d₃ h₁ h₂ h₃

omit ht in
/-- The small variables and the spatial differential of all variables are bounded by the arrays,
with a numerical factor. -/
theorem exists_state_le : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {S : ℝ} (T : TransportedDatum S) (σ : Sign)
    (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space, ‖(state T σ θ t x).2‖ ≤ κ * jets T σ θ t x 2 1 ∧
      ‖fderiv ℝ (state T σ θ t) x‖ ≤ κ * jets T σ θ t x 2 1 := by
  obtain ⟨R,hR⟩ := exists_reconstruct
  refine ⟨9 * ‖R‖ + 1,by linarith [norm_nonneg R],fun {S} T σ θ t ht x => ?_⟩
  have hj : jets T σ θ t x 2 1 = jet T σ θ t x 1 + jet T σ θ t x 2 +
      (‖ordered 0 (secondEntries T t) x‖ + ‖ordered 1 (secondEntries T t) x‖) := by
    rw [jets,show Finset.Icc 1 2 = {1,2} from rfl,Finset.sum_pair (by decide),
      Finset.sum_range_succ,Finset.sum_range_one]
  have p₁ := jet_nonneg T σ θ t x 1
  have p₂ := jet_nonneg T σ θ t x 2
  have p₃ := norm_nonneg (ordered 0 (secondEntries T t) x)
  have p₄ := norm_nonneg (ordered 1 (secondEntries T t) x)
  have pR := norm_nonneg R
  have h₁ : ‖fderiv ℝ (coefficients T σ θ t) x‖ ≤ 3 * (‖R‖ * jet T σ θ t x 1) :=
    fderiv_le fun a => coefficients_term hR ht x a
  have h₂ : ‖fderiv ℝ (fderiv ℝ (coefficients T σ θ t)) x‖ ≤ 9 * (‖R‖ * jet T σ θ t x 2) :=
    fderiv₂_le (coefficients_smooth ht) fun a => coefficients_term hR ht x a
  have h₃ : ‖T.slab.k (t,x)‖ ≤ ‖R‖ * ‖ordered 0 (secondEntries T t) x‖ :=
    second_term hR ht x (l := 0) Fin.elim0
  have h₄ : ‖fderiv ℝ (fun y : Space => T.slab.k (t,y)) x‖ ≤
      3 * (‖R‖ * ‖ordered 1 (secondEntries T t) x‖) := fderiv_le fun a => second_term hR ht x a
  have g (c u : ℝ) (hc : c ≤ 9) (hu : 0 ≤ u) (hle : u ≤ jets T σ θ t x 2 1) :
      c * (‖R‖ * u) ≤ (9 * ‖R‖ + 1) * jets T σ θ t x 2 1 := by
    have h₀ : 0 ≤ jets T σ θ t x 2 1 := hu.trans hle
    have h₅ : ‖R‖ * u ≤ ‖R‖ * jets T σ θ t x 2 1 := mul_le_mul_of_nonneg_left hle pR
    have h₆ : c * (‖R‖ * u) ≤ 9 * (‖R‖ * u) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg pR hu)
    linarith
  have b₁ := h₁.trans (g 3 _ (by norm_num) p₁ (by rw [hj]; linarith))
  have b₂ := h₂.trans (g 9 _ le_rfl p₂ (by rw [hj]; linarith))
  have b₃ := h₃.trans ((one_mul _).symm.le.trans (g 1 _ (by norm_num) p₃ (by rw [hj]; linarith)))
  have b₄ := h₄.trans (g 3 _ (by norm_num) p₄ (by rw [hj]; linarith))
  refine ⟨?_,?_⟩
  · rw [Prod.norm_def]
    exact max_le b₁ b₃
  · exact state_le ht b₁ b₂ b₄

end Curvature.Strategy.Provisional.ScreenJets
