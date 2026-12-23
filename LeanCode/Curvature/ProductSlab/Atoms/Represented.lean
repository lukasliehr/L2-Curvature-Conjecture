import Curvature.ProductSlab.Atoms.Approximation
import Curvature.ProductSlab.Atoms.CutWeak
import Curvature.ProductSlab.Atoms.LeafLimits

/-!
# Mixed and compact test bounds for represented potentials

Theorem `st:improve2B:fixed:potential`. Finite lists of cut atoms approximate the derivatives of a
represented potential up to `2^{-n}` on the n-th cylinder, with convergent costs. Fatou's lemma on
the leaves and in time gives the bound of the gradient in `L²_tL⁷`. The lower limit of the majorants
of the lists bounds the null forms of the weak second derivatives in the gradient dual.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (along)
open Restart.Completed (ofFunction)
open Wave (Point)
open Wave.Normal

namespace Product

variable {S : ℝ} (P : Product S)

/-- The null forms `Q_{ij}(x,y)` of two triples of fields are bounded in the gradient dual of
almost every leaf by a function H of the time with `‖H‖_{L²(dt)} ≤ C`. One function serves all slots
i, j and all compact smooth complex tests, and the pairings converge absolutely. -/
def FormBound (x y : Fin 3 → Point 3 → ℂ) (C : ℝ≥0∞) : Prop :=
  ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 ≤ H t) ∧ eLpNorm H 2 (volume.restrict (Icc 0 S)) ≤ C ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ i j : Fin 3, ∀ v : Space → ℂ, ContDiff ℝ ∞ v →
      HasCompactSupport v → Integrable (fun z => nullForm x y i j (t,z) * v z) (P.μ t) ∧
        ‖∫ z, nullForm x y i j (t,z) * v z ∂P.μ t‖ₑ ≤
          ENNReal.ofReal (H t) * P.sliceNorm 2 (P.grad fun p => v p.2) t

variable {P}

theorem FormBound.congr {x y x' y' : Fin 3 → Point 3 → ℂ} {C : ℝ≥0∞} (h : P.FormBound x y C)
    (hx : ∀ m, x m =ᵐ[P.vol] x' m) (hy : ∀ m, y m =ᵐ[P.vol] y' m) : P.FormBound x' y' C := by
  obtain ⟨H,hm,h₀,hn,hb⟩ := h
  refine ⟨H,hm,h₀,hn,?_⟩
  filter_upwards [hb,P.ae_leaves ((ae_all_iff.mpr hx).and (ae_all_iff.mpr hy))] with t hb ht i j v
    hv hs
  have he : (fun z => nullForm x y i j (t,z) * v z) =ᵐ[P.μ t]
      fun z => nullForm x' y' i j (t,z) * v z := by
    filter_upwards [ht] with z hz
    simp only [nullForm,hz.1 _,hz.2 _]
  obtain ⟨a,b⟩ := hb i j v hv hs
  exact ⟨a.congr he,(congrArg (‖·‖ₑ) (integral_congr_ae he)).symm.trans_le b⟩

theorem mixed_congr_ae {E : Type*} [NormedAddCommGroup E] {f g : Point 3 → E} (h : f =ᵐ[P.vol] g)
    (q r : ℝ≥0∞) : P.mixed q r f = P.mixed q r g :=
  eLpNorm_congr_ae ((P.ae_leaves h).mono fun _ ht => eLpNorm_congr_ae ht)

/-- The gradient of a compact smooth test is square integrable on every leaf. -/
theorem test_gradient {t : ℝ} (ht : t ∈ Icc 0 S) {v : Space → ℂ} (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) : P.sliceNorm 2 (P.grad fun p => v p.2) t < ⊤ := by
  haveI := P.slice_locallyFinite ht
  have hc : Continuous fun x : Space => P.grad (fun p => v p.2) (t,x) :=
    slice_continuous (P.grad_smooth (hv.comp contDiff_snd).contDiffOn).continuousOn ht
  refine (hc.memLp_of_hasCompactSupport ((hs.fderiv ℝ).mono fun x hx h => hx ?_)).2
  refine PiLp.ext fun i => ?_
  change fderiv ℝ v x (P.e i (t,x)) = 0
  rw [h]
  rfl

end Product

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] {D : AtomData P K X}

section Lists

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cut_sum_measurable {A : Finset ι} {c : ι → ℝ → ℝ} {F : ι → Point 3 → E}
    (hc : ∀ a, Measurable (c a)) (hF : ∀ a, ContinuousOn (F a) (strip 0 S)) :
    AEStronglyMeasurable (fun p => ∑ a ∈ A, c a p.1 • F a p) (volume.restrict (strip 0 S)) :=
  Finset.aestronglyMeasurable_fun_sum A fun a _ =>
    ((hc a).comp measurable_fst).aestronglyMeasurable.smul
      ((hF a).aestronglyMeasurable (strip_measurable S))

variable [Fintype ι] (U : CutAtoms D ι) (i k : Fin 3)

/-- The derivatives of a finite list are measurable on the slab. -/
theorem CutAtoms.measurable : AEStronglyMeasurable (P.grad U.field) (volume.restrict (strip 0 S)) ∧
    AEStronglyMeasurable (P.d i U.field) (volume.restrict (strip 0 S)) ∧
    AEStronglyMeasurable (P.d i (P.d k U.field)) (volume.restrict (strip 0 S)) := by
  have h₀ (a) := P.atom_smooth (U.rep_smooth a) D.R
  exact ⟨(cut_sum_measurable U.coefficient_measurable fun a =>
      (P.grad_smooth (h₀ a)).continuousOn).congr (ae_restrict_of_forall_mem (strip_measurable S)
        fun p hp => (Product.grad_combination h₀ hp).symm),
    (cut_sum_measurable U.coefficient_measurable fun a =>
      (P.d_smooth (h₀ a) i).continuousOn).congr (ae_restrict_of_forall_mem (strip_measurable S)
        fun p hp => (U.deriv_field hp i k).1.symm),
    (cut_sum_measurable U.coefficient_measurable fun a =>
      (P.d_smooth (P.d_smooth (h₀ a) k) i).continuousOn).congr (ae_restrict_of_forall_mem
        (strip_measurable S) fun p hp => (U.deriv_field hp i k).2.symm)⟩

/-- The derivatives of a finite list are continuous on every leaf. -/
theorem CutAtoms.leaf_continuous {t : ℝ} (ht : t ∈ Icc 0 S) :
    (Continuous fun x : Space => P.grad U.field (t,x)) ∧
      Continuous fun x : Space => P.d i (P.d k U.field) (t,x) := by
  have h₀ (a) := P.atom_smooth (U.rep_smooth a) D.R
  constructor
  · refine Continuous.congr (continuous_finsetSum Finset.univ fun a _ => (slice_continuous
      (P.grad_smooth (h₀ a)).continuousOn ht).const_smul (U.coefficient a t)) fun x => ?_
    exact (Product.grad_combination h₀ (p := (t,x)) ⟨ht,mem_univ x⟩).symm
  · refine Continuous.congr (continuous_finsetSum Finset.univ fun a _ => (slice_continuous
      (P.d_smooth (P.d_smooth (h₀ a) k) i).continuousOn ht).const_smul (U.coefficient a t))
        fun x => ?_
    exact (U.deriv_field (p := (t,x)) ⟨ht,mem_univ x⟩ i k).2.symm

end Lists

namespace AtomData

variable {h h' : Births S → X}

/-- Finite lists of cut atoms with convergent costs whose gradients converge almost everywhere and
whose second derivatives converge in `L²` on every cube of almost every leaf. -/
theorem approximating_lists (hh : Integrable h (birthMeasure S)) :
    ∃ (N : ℕ → ℕ) (U : ∀ n, CutAtoms D (Fin (N n))),
      Tendsto (fun n => (U n).cost) atTop (𝓝 (∫ γ, D.budget (h γ) ∂birthMeasure S)) ∧
      (∀ᵐ p ∂P.vol, ∀ i, Tendsto (fun n => P.d i (U n).field p) atTop
        (𝓝 (D.birthFirst h i p))) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ (i k : Fin 3) (R : ℕ), Tendsto (fun n =>
        eLpNorm (fun x => P.d i (P.d k (U n).field) (t,x) - D.birthSecond h i k (t,x)) 2
          ((P.μ t).restrict (Impulse.cube R))) atTop (𝓝 0) := by
  have h₀ (n : ℕ) : (0:ℝ) < (1 / 2) ^ n := by positivity
  choose N U hU using fun n : ℕ => births_approximation (D := D) hh
    (Impulse.cylinder_compact S n) (cylinder_strip n) (h₀ n)
  have h₁ (n : ℕ) (i : Fin 3) := (Finset.single_le_sum (f := fun i => eLpNorm (fun p =>
    P.d i (U n).field p - D.birthFirst h i p) 2 (P.volumeOn (Impulse.cylinder S n)))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        ((le_add_left le_rfl).trans ((le_add_right le_rfl).trans (hU n).le))
  have h₂ (n : ℕ) (i k : Fin 3) := (Finset.single_le_sum (f := fun k => eLpNorm (fun p =>
    P.d i (P.d k (U n).field) p - D.birthSecond h i k p) 2 (P.volumeOn (Impulse.cylinder S n)))
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans ((Finset.single_le_sum
        (f := fun i => ∑ k, eLpNorm (fun p => P.d i (P.d k (U n).field) p -
          D.birthSecond h i k p) 2 (P.volumeOn (Impulse.cylinder S n)))
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans ((le_add_left le_rfl).trans (hU n).le))
  have hm (i k : Fin 3) := And.intro
    (P.measurable_of_cylinders fun L => (D.birth_square hh i k L).1)
    (P.measurable_of_cylinders fun L => (D.birth_square hh i k L).2)
  refine ⟨N,U,?_,ae_all_iff.mpr fun i => ?_,ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ) / 2) (by norm_num)
        (by norm_num)))
    exact (ENNReal.ofReal_le_ofReal_iff (h₀ n).le).mp
      ((le_add_right (le_add_right le_rfl)).trans (hU n).le)
  · filter_upwards [(P.leaf_limits D.regular (fun n => ((U n).measurable i i).2.1.sub (hm i i).1)
      fun n => h₁ n i).1] with p hp
    exact tendsto_sub_nhds_zero_iff.mp hp
  · exact (P.leaf_limits D.regular (fun n => ((U n).measurable i k).2.2.sub (hm i k).2)
      fun n => h₂ n i k).2

/-- The bound `‖dB‖_{L²_tL⁷} ≤ C_K∫b(h_γ)dν`. -/
theorem births_mixed (hh : Integrable h (birthMeasure S)) :
    P.mixed 2 7 (fun p => WithLp.toLp 2 fun i => D.birthFirst h i p) ≤
      ENNReal.ofReal (atomConstant K * ∫ γ, D.budget (h γ) ∂birthMeasure S) := by
  obtain ⟨N,U,hc,h₁,-⟩ := approximating_lists (D := D) hh
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      P.sliceNorm 7 (fun p => WithLp.toLp 2 fun i => D.birthFirst h i p) t ≤
        liminf (fun n => P.sliceNorm 7 (P.grad (U n).field) t) atTop := by
    filter_upwards [P.ae_leaves h₁,ae_restrict_mem measurableSet_Icc] with t ht hI
    refine Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => ((U n).leaf_continuous 0 0 hI).1.aestronglyMeasurable) _ ?_
    filter_upwards [ht] with x hx
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr hx)
  refine (TimeNorms.mono hs).trans ((square_liminf fun n => P.sliceNorm_measurable
    ((U n).measurable 0 0).1 (by norm_num) (by norm_num)).trans ?_)
  exact (liminf_le_liminf (.of_forall fun n => (cut_atoms D (U n) (U n)).1)).trans_eq
    (ENNReal.tendsto_ofReal (hc.const_mul _)).liminf_eq

/-- The null forms of the weak second derivatives in the gradient dual, with the product of the two
budgets. -/
theorem births_form (hh : Integrable h (birthMeasure S)) (hh' : Integrable h' (birthMeasure S))
    (k l : Fin 3) : P.FormBound (fun m => D.birthSecond h m k) (fun m => D.birthSecond h' m l)
      (ENNReal.ofReal (atomConstant K * ((∫ γ, D.budget (h γ) ∂birthMeasure S) *
        ∫ γ, D.budget (h' γ) ∂birthMeasure S))) := by
  obtain ⟨N,U,hc,-,h₂⟩ := approximating_lists (D := D) hh
  obtain ⟨N',U',hc',-,h₂'⟩ := approximating_lists (D := D) hh'
  choose H hm h₀ hn hb using fun n => (cut_atoms D (U n) (U' n)).2 k l
  let G (t : ℝ) : ℝ≥0∞ := liminf (fun n => ENNReal.ofReal (H n t)) atTop
  have hG : Measurable G := .liminf fun n => (hm n).ennreal_ofReal
  have hN : eLpNorm G 2 (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (atomConstant K * ((∫ γ, D.budget (h γ) ∂birthMeasure S) *
        ∫ γ, D.budget (h' γ) ∂birthMeasure S)) := by
    refine (square_liminf fun n => (hm n).ennreal_ofReal.aemeasurable).trans ?_
    have he (n : ℕ) : eLpNorm (fun t => ENNReal.ofReal (H n t)) 2 (volume.restrict (Icc 0 S)) =
        eLpNorm (H n) 2 (volume.restrict (Icc 0 S)) :=
      eLpNorm_congr_enorm_ae (.of_forall fun t => by
        rw [enorm_eq_self,Real.enorm_eq_ofReal (h₀ n t)])
    exact (liminf_le_liminf (.of_forall fun n => (he n).trans_le (hn n))).trans_eq
      (ENNReal.tendsto_ofReal ((hc.mul hc').const_mul _)).liminf_eq
  have hf : ∀ᵐ t ∂volume.restrict (Icc 0 S), G t ^ 2 < ⊤ :=
    Background.finite_ae (hG.pow_const 2).aemeasurable (by
      rw [← square_extended]
      exact ENNReal.pow_ne_top (hN.trans_lt ENNReal.ofReal_lt_top).ne)
  have hv {h : Births S → X} (hh : Integrable h (birthMeasure S)) (k : Fin 3) :
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ m,
        AEStronglyMeasurable (fun x => D.birthSecond h m k (t,x)) (P.μ t) :=
    ae_all_iff.mpr fun m => P.leaves_measurable
      (P.measurable_of_cylinders fun L => (D.birth_square hh m k L).2)
  refine ⟨fun t => (G t).toReal,hG.ennreal_toReal,fun t => ENNReal.toReal_nonneg,
    (eLpNorm_mono_enorm fun t => ?_).trans hN,?_⟩
  · rcases eq_or_ne (G t) ⊤ with ht|ht
    · rw [ht]
      exact le_top
    · rw [Real.enorm_toReal ht,enorm_eq_self]
  filter_upwards [h₂,h₂',hf,ae_all_iff.mpr hb,hv hh k,hv hh' l,ae_restrict_mem measurableSet_Icc]
    with t a a' hf hb hX hY ht i j v hv hs
  have hf' : G t ≠ ⊤ := (((ENNReal.pow_lt_top_iff).mp hf).resolve_right two_ne_zero).ne
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hv.continuous
  obtain ⟨L,hL⟩ := hs.isCompact.isBounded.exists_norm_le
  have hR : ∀ x ∉ Impulse.cube ⌈L⌉₊, v x = 0 := fun x hx => by
    by_contra hne
    exact hx (mem_cylinder (p := (t,x)) ⟨ht,mem_univ x⟩
      ((hL x (subset_tsupport v hne)).trans (Nat.le_ceil L))).2
  obtain ⟨p₁,p₂⟩ := pairing_tendsto (μ := (P.μ t).restrict (Impulse.cube ⌈L⌉₊))
    (X := fun m x => D.birthSecond h m k (t,x)) (Y := fun m x => D.birthSecond h' m l (t,x))
    (x := fun n m x => P.d m (P.d k (U n).field) (t,x))
    (y := fun n m x => P.d m (P.d l (U' n).field) (t,x))
    (fun m => (hX m).restrict) (fun m => (hY m).restrict)
    (fun n m => P.cube_memLp ht ((U n).leaf_continuous m k ht).2 _)
    (fun n m => P.cube_memLp ht ((U' n).leaf_continuous m l ht).2 _)
    (fun m => a m k _) (fun m => a' m l _) hv.continuous.aestronglyMeasurable hM i j
  have hz {F : Space → ℂ} (x : Space) (hx : x ∉ Impulse.cube ⌈L⌉₊) : F x * v x = 0 := by
    rw [hR x hx,mul_zero]
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp p₁,?_⟩
  · by_contra hc
    exact hx ((congrArg (_ * ·) (hR x hc)).trans (mul_zero _))
  simp only [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at p₂
  rw [ENNReal.ofReal_toReal hf',mul_comm,← ENNReal.liminf_mul_const_of_ne_top
    (Product.test_gradient ht hv hs).ne]
  exact p₂.enorm.liminf_eq.symm.trans_le (liminf_le_liminf (.of_forall fun n => hb n i j v hv hs))

end AtomData

/-- **Theorem `st:improve2B:fixed:potential`.** Let B and B' be scalar distributions with birth
representations h and h'. The budgets are finite, `‖dB‖_{L²_tL⁷} ≤ C_KP`, and the null forms of the
products of the weak second derivatives are bounded in the gradient dual of almost every leaf by a
measurable function H with `‖H‖_{L²(dt)} ≤ C_KPP'`. Every choice of locally square integrable
representatives of the weak derivatives is allowed. -/
theorem represented_potential {T T' : 𝓓'(openStrip 0 S, ℂ)} {h h' : Births S → X}
    (H : D.BirthRepresentation T h) (H' : D.BirthRepresentation T' h')
    {v : Fin 3 → Point 3 → ℂ} {w w' : Fin 3 → Fin 3 → Point 3 → ℂ}
    (hv : ∀ i L, MemLp (v i) 2 (P.volumeOn (Impulse.cylinder S L)))
    (hw : ∀ i k L, MemLp (w i k) 2 (P.volumeOn (Impulse.cylinder S L)))
    (hw' : ∀ i k L, MemLp (w' i k) 2 (P.volumeOn (Impulse.cylinder S L)))
    (dv : ∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (v i))
    (dw : ∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T) =
      ofFunction volume (openStrip 0 S) (w i k))
    (dw' : ∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T') =
      ofFunction volume (openStrip 0 S) (w' i k)) :
    (Integrable (fun γ => D.budget (h γ)) (birthMeasure S) ∧
      ∫ γ, D.budget (h γ) ∂birthMeasure S ≤ √2 * ∫ γ, ‖h γ‖ ∂birthMeasure S) ∧
    P.mixed 2 7 (fun p => WithLp.toLp 2 fun i => v i p) ≤
      ENNReal.ofReal (atomConstant K * ∫ γ, D.budget (h γ) ∂birthMeasure S) ∧
    ∀ k l, P.FormBound (fun m => w m k) (fun m => w' m l)
      (ENNReal.ofReal (atomConstant K * ((∫ γ, D.budget (h γ) ∂birthMeasure S) *
        ∫ γ, D.budget (h' γ) ∂birthMeasure S))) := by
  have e₁ (i) := AtomData.local_unique (P := P) (hv i)
    (fun L => (D.birth_square H.integrable i i L).1) ((dv i).symm.trans (H.first i))
  have e₂ (i k) := AtomData.local_unique (P := P) (hw i k)
    (fun L => (D.birth_square H.integrable i k L).2) ((dw i k).symm.trans (H.second i k))
  have e₂' (i k) := AtomData.local_unique (P := P) (hw' i k)
    (fun L => (D.birth_square H'.integrable i k L).2) ((dw' i k).symm.trans (H'.second i k))
  refine ⟨D.birth_budget H.integrable,?_,fun k l => (AtomData.births_form H.integrable
    H'.integrable k l).congr (fun m => (e₂ m k).symm) fun m => (e₂' m l).symm⟩
  refine (Product.mixed_congr_ae ?_ 2 7).trans_le (AtomData.births_mixed H.integrable)
  filter_upwards [ae_all_iff.mpr e₁] with p hp
  exact congrArg (WithLp.toLp 2) (funext hp)

end Curvature.ProductSlab.FixedPhase
