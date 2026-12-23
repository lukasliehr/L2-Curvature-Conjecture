import Curvature.Optical.CutTrace.Leaf
import Curvature.Optical.CutTrace.Real

/-!
# Uniform families of coefficients and half-order arrays

For `st:fd096-3:frame` and `st:fd096-3:expansion`. A family is indexed by
all admissible inputs at once, so that each constant precedes the input.
Coefficients are bounded with a square-integrable gradient. The scalar
components of the arrays have half-order norms controlled by the size.
Bilinear products of the two classes reduce to the scalar multiplier.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)
open Sharp.ProductEnvelope (cost cost_pos)
open Sobolev (Hs axis)
open Sobolev.VectorDistribution (L1Loc real_agreement)
open CutTrace (Weak Positive Coefficient multiplierCost multiplierCost_nonneg)

variable {ι : Type*} {η : ι → ℝ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniformly bounded smooth arrays with uniformly square-integrable gradient. -/
structure Coef (a : ι → X → E) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (a i)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, (∀ y, ‖a i y‖ ≤ K) ∧
    eLpNorm (fderiv ℝ (a i)) 2 volume ≤ ENNReal.ofReal K

/-- Smooth arrays whose scalar components are of the given size at order one half. -/
structure Half (η : ι → ℝ) (f : ι → X → E) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bound : ∀ ℓ : E →L[ℝ] ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, Weak (1/2) (fun y => ℓ (f i y)) (B * η i)

omit [NormedSpace ℝ E] in
theorem scaled {c d : ℝ} (hc : 0 ≤ c) {f : X → E} {p : ℝ≥0∞}
    (hf : eLpNorm f p volume ≤ ENNReal.ofReal d) :
    eLpNorm (fun y => c * ‖f y‖) p volume ≤ ENNReal.ofReal (c*d) := by
  rw [ENNReal.ofReal_mul hc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => by
    rw [norm_mul,Real.norm_of_nonneg hc,norm_norm]) p).trans (mul_le_mul_right hf _)

namespace Coef
variable {a a' : ι → X → E} {b : ι → X → F}

theorem const {v : ι → E} (h : ∃ K : ℝ, ∀ i, ‖v i‖ ≤ K) : Coef (fun i (_ : X) => v i) := by
  obtain ⟨K,hK⟩ := h
  refine ⟨fun _ => contDiff_const,max K 0,le_max_right _ _,fun i => ⟨fun _ =>
    (hK i).trans (le_max_left _ _),?_⟩⟩
  have he : fderiv ℝ (fun _ : X => v i) = fun _ => 0 := by funext y; exact fderiv_const_apply _
  rw [he]
  exact (eLpNorm_zero' (ε := X →L[ℝ] E)).trans_le zero_le

theorem clm (h : Coef a) (L : E →L[ℝ] F) : Coef (fun i y => L (a i y)) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  refine ⟨fun i => L.contDiff.comp (h.smooth i),‖L‖*K,by positivity,fun i => ⟨fun y =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb i).1 y) (norm_nonneg _)),?_⟩⟩
  have he (y : X) : ‖fderiv ℝ (fun z => L (a i z)) y‖ ≤ ‖L‖ * ‖fderiv ℝ (a i) y‖ := by
    have hd := L.hasFDerivAt.comp y ((h.smooth i).differentiable (by simp) y).hasFDerivAt
    rw [show (fun z => L (a i z)) = ⇑L ∘ a i from rfl,hd.fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans
    (mul_le_mul_right (hb i).2 _)

theorem bilin (B : E →L[ℝ] F →L[ℝ] G) (h : Coef a) (k : Coef b) :
    Coef (fun i y => B (a i y) (b i y)) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  obtain ⟨L,hL,hc⟩ := k.bound
  have hD (i : ι) (y : X) : ‖fderiv ℝ (fun z => B (a i z) (b i z)) y‖ ≤
      ‖B‖*L * ‖fderiv ℝ (a i) y‖ + ‖B‖*K * ‖fderiv ℝ (b i) y‖ := by
    have hd := B.hasFDerivAt_of_bilinear ((h.smooth i).differentiable (by simp) y).hasFDerivAt
      ((k.smooth i).differentiable (by simp) y).hasFDerivAt
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · refine ((B.precompL X).le_opNorm₂ _ _).trans ?_
      have h₁ := B.norm_precompL_le X
      have h₂ := (hc i).1 y
      calc _ ≤ ‖B‖ * ‖fderiv ℝ (a i) y‖ * L := by gcongr
        _ = _ := by ring
    · refine ((B.precompR X).le_opNorm₂ _ _).trans ?_
      have h₁ := B.norm_precompR_le X
      have h₂ := (hb i).1 y
      calc _ ≤ ‖B‖ * K * ‖fderiv ℝ (b i) y‖ := by gcongr
        _ = _ := by ring
  refine ⟨fun i => B.isBoundedBilinearMap.contDiff.comp ((h.smooth i).prodMk (k.smooth i)),
    ‖B‖*L*K+‖B‖*K*L,by positivity,fun i => ⟨fun y => ?_,?_⟩⟩
  · refine (B.le_opNorm₂ _ _).trans ?_
    have h₁ := (hb i).1 y
    have h₂ := (hc i).1 y
    have h₃ : 0 ≤ ‖B‖*L*K := by positivity
    calc _ ≤ ‖B‖ * K * L := by gcongr
      _ ≤ _ := le_add_of_nonneg_left h₃
  · have hm₁ : AEStronglyMeasurable (fun y => ‖B‖*L * ‖fderiv ℝ (a i) y‖) volume :=
      (((h.smooth i).continuous_fderiv (by simp)).norm.const_mul _).aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (fun y => ‖B‖*K * ‖fderiv ℝ (b i) y‖) volume :=
      (((k.smooth i).continuous_fderiv (by simp)).norm.const_mul _).aestronglyMeasurable
    refine (eLpNorm_mono_real (hD i)).trans ((eLpNorm_add_le hm₁ hm₂ one_le_two).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (scaled (by positivity) (hb i).2) (scaled (by positivity) (hc i).2)

theorem prodMk (h : Coef a) (k : Coef b) : Coef (fun i y => (a i y,b i y)) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  obtain ⟨L,hL,hc⟩ := k.bound
  refine ⟨fun i => (h.smooth i).prodMk (k.smooth i),K+L,add_nonneg hK hL,fun i => ⟨fun y =>
    (norm_prod_le_iff.mpr ⟨((hb i).1 y).trans (le_add_of_nonneg_right hL),
      ((hc i).1 y).trans (le_add_of_nonneg_left hK)⟩),?_⟩⟩
  have he (y : X) : ‖fderiv ℝ (fun z => (a i z,b i z)) y‖ ≤
      ‖fderiv ℝ (a i) y‖ + ‖fderiv ℝ (b i) y‖ := by
    rw [(((h.smooth i).differentiable (by simp) y).hasFDerivAt.prodMk
      ((k.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv,ContinuousLinearMap.opNorm_prod,
      Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  rw [ENNReal.ofReal_add hK hL]
  refine (eLpNorm_mono_real he).trans ((eLpNorm_add_le
    ((h.smooth i).continuous_fderiv (by simp)).norm.aestronglyMeasurable
    ((k.smooth i).continuous_fderiv (by simp)).norm.aestronglyMeasurable one_le_two).trans ?_)
  rw [eLpNorm_norm,eLpNorm_norm]
  exact add_le_add (hb i).2 (hc i).2

theorem add (h : Coef a) (k : Coef a') : Coef (fun i y => a i y + a' i y) :=
  (h.prodMk k).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem neg (h : Coef a) : Coef (fun i y => -a i y) := h.clm (-ContinuousLinearMap.id ℝ E)

theorem sub (h : Coef a) (k : Coef a') : Coef (fun i y => a i y - a' i y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem smul {s : ι → X → ℝ} (hs : Coef s) (h : Coef a) : Coef (fun i y => s i y • a i y) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs h

theorem mul {s t : ι → X → ℝ} (hs : Coef s) (ht : Coef t) : Coef (fun i y => s i y * t i y) :=
  hs.smul ht

theorem sum {κ : Type*} {s : Finset κ} {u : κ → ι → X → E} (h : ∀ k ∈ s, Coef (u k)) :
    Coef (fun i y => ∑ k ∈ s, u k i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) (v := fun _ => (0:E)) ⟨0,fun _ => by simp⟩
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A smooth function on a neighbourhood of a compact range. -/
theorem comp {Φ : E → F} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (h : Coef a) (hm : ∀ i y, a i y ∈ K) :
    Coef (fun i y => Φ (a i y)) := by
  obtain ⟨L,hL,hb⟩ := h.bound
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hs)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hs)
  refine ⟨fun i => contDiffOn_univ.mp (hΦ.comp (h.smooth i).contDiffOn fun y _ => hs (hm i y)),
    |A| + |B| * L,by positivity,fun i => ⟨fun y => (hA _ (hm i y)).trans ((le_abs_self A).trans
      (le_add_of_nonneg_right (by positivity))),?_⟩⟩
  have he (y : X) : ‖fderiv ℝ (fun z => Φ (a i z)) y‖ ≤ |B| * ‖fderiv ℝ (a i) y‖ := by
    have hd := ((hΦ.contDiffAt (hU.mem_nhds (hs (hm i y)))).differentiableAt
      (by simp)).hasFDerivAt.comp y ((h.smooth i).differentiable (by simp) y).hasFDerivAt
    rw [show (fun z => Φ (a i z)) = Φ ∘ a i from rfl,hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hB _ (hm i y)).trans (le_abs_self B)) (norm_nonneg _))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans ?_
  refine (mul_le_mul_right (hb i).2 _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg _))

/-- A continuous condition on the range can be added to the uniform bound. -/
theorem comp_closed [FiniteDimensional ℝ E] {Φ : E → F} {K U : Set E} (hK : IsClosed K)
    (hU : IsOpen U) (hs : K ⊆ U) (hΦ : ContDiffOn ℝ ∞ Φ U) (h : Coef a)
    (hm : ∀ i y, a i y ∈ K) : Coef (fun i y => Φ (a i y)) := by
  obtain ⟨L,hL,hb⟩ := h.bound
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  exact h.comp ((isCompact_closedBall (0:E) L).inter_right hK) hU (inter_subset_right.trans hs) hΦ
    fun i y => ⟨mem_closedBall_zero_iff.mpr ((hb i).1 y),hm i y⟩

theorem inv {s : ι → X → ℝ} (h : Coef s) {c : ℝ} (hc : 0 < c) (hs : ∀ i y, c ≤ |s i y|) :
    Coef (fun i y => (s i y)⁻¹) := by
  refine h.comp_closed (Φ := fun r : ℝ => r⁻¹) (K := {r | c ≤ |r|}) (U := {0}ᶜ)
    (isClosed_le continuous_const continuous_abs) isOpen_compl_singleton ?_ ?_ hs
  · intro r hr he
    rw [mem_singleton_iff] at he
    rw [mem_setOf_eq,he,abs_zero] at hr
    exact hr.not_gt hc
  · exact fun r hr => (contDiffAt_inv ℝ hr).contDiffWithinAt

theorem coefficient {s : ι → X → ℝ} (h : Coef s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, Coefficient (s i) K := by
  obtain ⟨K,hK,hb⟩ := h.bound
  exact ⟨K,hK,fun i => ⟨h.smooth i,fun y => ((Real.norm_eq_abs _).symm.trans_le ((hb i).1 y)),
    (hb i).2⟩⟩

end Coef

/-- The weak half-order bound of a continuous scalar comes from an element of
the real Sobolev space with that function as its representative. -/
theorem positive_of_weak {f : X → ℝ} {B : ℝ} (h : Weak (1/2) f B) : Positive (1/2) f B := by
  obtain ⟨hf,u,hu,hn⟩ := h.realizes
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨ha,u,?_,?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff h.nonneg,ofReal_norm,hn]
    exact h.size_le
  · have hh := (real_agreement ha (L1Loc.ofFunction ℝ hf) u).mp hu.symm
    exact hh.symm.trans (L1Loc.repr_ofFunction ℝ hf)

end Curvature.Optical.InitialCap
