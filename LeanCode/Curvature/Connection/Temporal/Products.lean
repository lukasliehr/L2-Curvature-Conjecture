import Curvature.Connection.Temporal.Background
import Curvature.Sequence.Holder

/-!
# Products and interpolation of norm-continuous paths

Lemma `st:fm040-2:lp-products`. The increment of a bilinear expression splits into two products,
so continuity follows from Hölder's inequality. A finite product of scalar paths is an induction
over the factors. Interpolation is applied to the increments themselves.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Connection.Temporal

open Coulomb.Window (LpPath lpPath_iff)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p₁ p₂ p r : ℝ≥0∞} {I : Set ℝ}

theorem one_le_factors (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : 1 ≤ p) : 1 ≤ p₁ ∧ 1 ≤ p₂ := by
  have h₀ : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  exact ⟨ENNReal.inv_le_one.mp ((le_self_add.trans_eq h).trans h₀),
    ENNReal.inv_le_one.mp ((le_add_self.trans_eq h).trans h₀)⟩

theorem small_products {β : Type*} {l : Filter β} {A B : β → ℝ≥0∞} {K c d : ℝ≥0∞} (hK : K ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) (hA : Tendsto A l (𝓝 0)) (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun s => K * A s * (B s + c) + K * d * B s) l (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.const_mul (a := K) hA (Or.inr hK)
  have h₂ := hB.add_const c
  rw [mul_zero] at h₁
  rw [zero_add] at h₂
  have h₃ := ENNReal.Tendsto.mul h₁ (Or.inr hc) h₂ (Or.inr ENNReal.zero_ne_top)
  have h₄ := ENNReal.Tendsto.const_mul (a := K * d) hB (Or.inr (ENNReal.mul_ne_top hK hd))
  simpa only [zero_mul,mul_zero,add_zero] using h₃.add h₄

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem bilinear_bound (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (T : E →L[ℝ] F →L[ℝ] G) {u : α → E} {v : α → F}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => T (u x) (v x)) p μ ≤
      ENNReal.ofReal ‖T‖ * eLpNorm u p₁ μ * eLpNorm v p₂ μ := by
  haveI : ENNReal.HolderTriple p₁ p₂ p := ⟨h⟩
  exact eLpNorm_le_mul_of_ae_le_mul (r := p) hu hv (norm_nonneg T)
    (h := fun x => T (u x) (v x)) (.of_forall fun x => T.le_opNorm₂ _ _)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace G] [BorelSpace G]
    {u : ℝ → α → E} {v : ℝ → α → F}

/-- A bounded bilinear operation on two paths at conjugate exponents. -/
theorem _root_.Curvature.Coulomb.Window.LpPath.bilinear (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : 1 ≤ p)
    (T : E →L[ℝ] F →L[ℝ] G) (hu : LpPath I p₁ μ u) (hv : LpPath I p₂ μ v) :
    LpPath I p μ fun t x => T (u t x) (v t x) := by
  have su (t : ℝ) (ht : t ∈ I) := (hu.borel t ht).aestronglyMeasurable (μ := μ)
  have sv (t : ℝ) (ht : t ∈ I) := (hv.borel t ht).aestronglyMeasurable (μ := μ)
  have hT : Continuous fun z : E × F => T z.1 z.2 :=
    (T.continuous.comp continuous_fst).clm_apply continuous_snd
  have hm (t : ℝ) (ht : t ∈ I) : Measurable fun x => T (u t x) (v t x) :=
    hT.measurable.comp ((hu.borel t ht).prodMk (hv.borel t ht))
  refine ⟨hm,fun t ht => (bilinear_bound h T (su t ht) (sv t ht)).trans_lt ?_,fun t ht => ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.finite t ht))
      (hv.finite t ht)
  have h₁ := hu.continuous t ht
  have h₂ := hv.continuous t ht
  have hl := small_products (K := ENNReal.ofReal ‖T‖) ENNReal.ofReal_ne_top (hv.finite t ht).ne
    (hu.finite t ht).ne h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : ((fun x => T (u s x) (v s x)) - fun x => T (u t x) (v t x)) =
      (fun x => T ((u s - u t) x) (v s x)) + fun x => T (u t x) ((v s - v t) x) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,map_sub,sub_apply]
    abel
  have md : AEStronglyMeasurable (u s - u t) μ := (su s hs).sub (su t ht)
  have md' : AEStronglyMeasurable (v s - v t) μ := (sv s hs).sub (sv t ht)
  have hv' : eLpNorm (v s) p₂ μ ≤ eLpNorm (v s - v t) p₂ μ + eLpNorm (v t) p₂ μ := by
    have := eLpNorm_add_le md' (sv t ht) (one_le_factors h hp).2
    rwa [sub_add_cancel] at this
  rw [he]
  refine (eLpNorm_add_le ?_ ?_ hp).trans (add_le_add ?_ ?_)
  · exact hT.comp_aestronglyMeasurable (md.prodMk (sv s hs))
  · exact hT.comp_aestronglyMeasurable ((su t ht).prodMk md')
  · exact (bilinear_bound h T md (sv s hs)).trans (mul_le_mul_right hv' _)
  · exact bilinear_bound h T (su t ht) md'

end Bilinear

section Products

variable {ι : Type*} {q : ι → ℝ≥0∞} {u : ι → ℝ → α → ℝ}

theorem product_norm (S : Finset ι) : ∀ {p : ℝ≥0∞}, ∑ j ∈ S, (q j)⁻¹ = p⁻¹ → ∀ {f : ι → α → ℝ},
    (∀ j ∈ S, AEStronglyMeasurable (f j) μ) →
      eLpNorm (fun x => ∏ j ∈ S, f j x) p μ ≤ ∏ j ∈ S, eLpNorm (f j) (q j) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p hp f _
    obtain rfl : p = ⊤ := by simpa using hp.symm
    simp only [Finset.prod_empty]
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x => le_rfl)).trans_eq (by simp)
  | insert i S hi ih =>
    intro p hp f hf
    rw [Finset.sum_insert hi] at hp
    have hq : ∑ j ∈ S, (q j)⁻¹ = ((∑ j ∈ S, (q j)⁻¹)⁻¹)⁻¹ := (inv_inv _).symm
    have hS := ih hq (f := f) fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hm : AEStronglyMeasurable (fun x => ∏ j ∈ S, f j x) μ :=
      Finset.aestronglyMeasurable_fun_prod _ fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi]
    exact (holder_bound (B := fun a b : ℝ => a * b) (p₂ := (∑ j ∈ S, (q j)⁻¹)⁻¹)
      (by rw [inv_inv,hp]) (fun a b => (norm_mul a b).le) (hf i (Finset.mem_insert_self _ _))
      hm).trans (mul_le_mul_right hS _)

/-- **Lemma `st:fm040-2:lp-products`, products** of real functions. The number of factors is
arbitrary, and the empty product is the constant one in `L^∞`. -/
theorem path_product (S : Finset ι) : ∀ {p : ℝ≥0∞}, 1 ≤ p → ∑ j ∈ S, (q j)⁻¹ = p⁻¹ →
    (∀ j ∈ S, LpPath I (q j) μ (u j)) →
      LpPath I p μ (fun t x => ∏ j ∈ S, u j t x) ∧
      ∀ t ∈ I, eLpNorm (fun x => ∏ j ∈ S, u j t x) p μ ≤ ∏ j ∈ S, eLpNorm (u j t) (q j) μ := by
  classical
  intro p h₁ hp hu
  refine ⟨?_,fun t ht => product_norm S hp fun j hj => ((hu j hj).borel t ht).aestronglyMeasurable⟩
  induction S using Finset.induction_on generalizing p with
  | empty =>
    obtain rfl : p = ⊤ := by simpa using hp.symm
    simp only [Finset.prod_empty]
    refine ⟨fun _ _ => measurable_const,fun _ _ => (memLp_top_const (1:ℝ)).2,fun t _ => ?_⟩
    simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds
  | insert i S hi ih =>
    rw [Finset.sum_insert hi] at hp
    have he : (q i)⁻¹ + ((∑ j ∈ S, (q j)⁻¹)⁻¹)⁻¹ = p⁻¹ := by rw [inv_inv,hp]
    have hS := ih (one_le_factors he h₁).2 (inv_inv _).symm fun j hj =>
      hu j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).bilinear he h₁ (ContinuousLinearMap.mul ℝ ℝ) hS

/-- **Lemma `st:fm040-2:lp-products`, products.** For continuous paths of classes at exponents
`p_j` with `1/p = ∑ 1/p_j`, the product path is continuous into `Lᵖ` and its norm at each time is
at most the product of the norms. -/
theorem lp_products {l : ℕ} {q : Fin l → ℝ≥0∞} {p : ℝ≥0∞} [Fact (1 ≤ p)] [∀ j, Fact (1 ≤ q j)]
    (hp : ∑ j, (q j)⁻¹ = p⁻¹) {u : ∀ j, ℝ → Lp ℝ (q j) μ} (hu : ∀ j, ContinuousOn (u j) I) :
    ∃ w : ℝ → Lp ℝ p μ, ContinuousOn w I ∧ ∀ t ∈ I,
      w t =ᵐ[μ] (fun x => ∏ j, u j t x) ∧ ‖w t‖ ≤ ∏ j, ‖u j t‖ := by
  have hb (j : Fin l) (t : ℝ) : Measurable (u j t) := (Lp.stronglyMeasurable (u j t)).measurable
  have hP (j : Fin l) : LpPath I (q j) μ fun t => u j t :=
    (lpPath_iff fun t _ => hb j t).mpr ⟨u j,fun _ _ => .rfl,hu j⟩
  obtain ⟨h,hn⟩ := path_product (u := fun j t => u j t) Finset.univ (Fact.out (p := 1 ≤ p)) hp
    fun j _ => hP j
  obtain ⟨w,hw,hc⟩ := (lpPath_iff h.borel).mp h
  refine ⟨w,hc,fun t ht => ⟨hw t ht,?_⟩⟩
  rw [Lp.norm_def,eLpNorm_congr_ae (hw t ht)]
  refine (ENNReal.toReal_mono (ENNReal.prod_lt_top fun j _ => Lp.eLpNorm_lt_top _).ne
    (hn t ht)).trans_eq ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => (Lp.norm_def _).symm

end Products

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {V : ℝ → α → E}

/-- A path in two spaces is a path at every exponent between them. -/
theorem _root_.Curvature.Coulomb.Window.LpPath.between {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1 - θ) / p₁ + ENNReal.ofReal θ / p₂ = p⁻¹) (h₁ : LpPath I p₁ μ V)
    (h₂ : LpPath I p₂ μ V) : LpPath I p μ V := by
  have hb {f : α → E} (hf : Measurable f) :=
    Sequence.interpolation (μ := μ) (f := f) hf.norm hθ he
  refine ⟨h₁.borel,fun t ht => (hb (h₁.borel t ht)).trans_lt ?_,fun t ht => ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ.2)
      (h₁.finite t ht).ne) (ENNReal.rpow_lt_top_of_nonneg hθ.1 (h₂.finite t ht).ne)
  have hc₁ := h₁.continuous t ht
  have hc₂ := h₂.continuous t ht
  have hs : Tendsto (fun s => eLpNorm (V s - V t) p₁ μ ^ (1 - θ) *
      eLpNorm (V s - V t) p₂ μ ^ θ) (𝓝[I] t) (𝓝 0) := by
    rcases hθ.1.eq_or_lt with rfl | h₀
    · simpa using hc₁
    have h₀' := (ENNReal.continuous_rpow_const (y := θ)).tendsto 0 |>.comp hc₂
    rw [ENNReal.zero_rpow_of_pos h₀] at h₀'
    have h₁' := (ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto 0 |>.comp hc₁
    have hf : (0:ℝ≥0∞) ^ (1 - θ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ.2) ENNReal.zero_ne_top
    simpa only [mul_zero,Function.comp_def] using
      ENNReal.Tendsto.mul h₁' (Or.inr ENNReal.zero_ne_top) h₀' (Or.inr hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact hb ((h₁.borel s hs').sub (h₁.borel t ht))

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
/-- The exponents between two and infinity. -/
theorem top_weights {r : ℝ} (hr : 2 ≤ r) : 1 - 2 / r ∈ Icc (0:ℝ) 1 ∧
    ENNReal.ofReal (1 - (1 - 2 / r)) / 2 + ENNReal.ofReal (1 - 2 / r) / ⊤ =
      (ENNReal.ofReal r)⁻¹ := by
  have h₀ : 0 < r := zero_lt_two.trans_le hr
  have h₁ : 2 / r ≤ 1 := (div_le_one h₀).mpr hr
  refine ⟨⟨sub_nonneg.mpr h₁,sub_le_self _ (by positivity)⟩,?_⟩
  rw [sub_sub_cancel,ENNReal.div_top,add_zero,ENNReal.ofReal_div_of_pos h₀,ENNReal.ofReal_ofNat,
    div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]

/-- **Lemma `st:fm040-2:lp-products`, interpolation** for Borel fields with values in a normed
space. -/
theorem path_interpolation (h₂ : LpPath I 2 μ V) (h : LpPath I ⊤ μ V) :
    (∀ r, 2 ≤ r → LpPath I r μ V) ∧ ∀ r : ℝ, 2 < r → ∀ t ∈ I,
      eLpNorm (V t) (ENNReal.ofReal r) μ ≤
        eLpNorm (V t) 2 μ ^ (2 / r) * eLpNorm (V t) ⊤ μ ^ (1 - 2 / r) := by
  refine ⟨fun r hr => ?_,fun r hr t ht => ?_⟩
  · rcases eq_or_ne r ⊤ with rfl | hr'
    · exact h
    have h₁ : 2 ≤ r.toReal := by
      simpa using ENNReal.toReal_mono hr' hr
    have hw := top_weights h₁
    rw [ENNReal.ofReal_toReal hr'] at hw
    exact h₂.between hw.1 hw.2 h
  · have hw := top_weights hr.le
    have hb := Sequence.interpolation (μ := μ) (f := V t) (h₂.borel t ht).norm hw.1 hw.2
    rwa [sub_sub_cancel] at hb

/-- **Lemma `st:fm040-2:lp-products`, interpolation.** A path of common classes that is continuous
into `L²` and `L^∞` is continuous into `Lʳ` for `2 ≤ r ≤ ∞`, with the stated bound. -/
theorem lp_interpolation {u : ℝ → Lp E 2 μ} {v : ℝ → Lp E ⊤ μ} (hu : ContinuousOn u I)
    (hv : ContinuousOn v I) (he : ∀ t ∈ I, u t =ᵐ[μ] v t) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 ≤ r) :
    ∃ w : ℝ → Lp E r μ, ContinuousOn w I ∧ (∀ t ∈ I, w t =ᵐ[μ] u t) ∧
      ∀ t ∈ I, 2 < r → r < ⊤ →
        ‖w t‖ ≤ ‖u t‖ ^ (2 / r.toReal) * ‖v t‖ ^ (1 - 2 / r.toReal) := by
  have hm (t : ℝ) : Measurable (u t) := (Lp.stronglyMeasurable (u t)).measurable
  have hP : LpPath I 2 μ fun t => u t :=
    (lpPath_iff fun t _ => hm t).mpr ⟨u,fun _ _ => .rfl,hu⟩
  have hP' : LpPath I ⊤ μ fun t => u t :=
    (lpPath_iff fun t _ => hm t).mpr ⟨v,fun t ht => (he t ht).symm,hv⟩
  obtain ⟨h₁,h₂⟩ := path_interpolation hP hP'
  obtain ⟨w,hw,hc⟩ := (lpPath_iff fun t _ => hm t).mp (h₁ r hr)
  refine ⟨w,hc,hw,fun t ht hr₁ hr₂ => ?_⟩
  have hr' : 2 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr₂.ne hr₁
  have hb := h₂ r.toReal hr' t ht
  have hθ := (top_weights hr'.le).1
  have h0 : 0 < 2 / r.toReal := by positivity
  rw [ENNReal.ofReal_toReal hr₂.ne] at hb
  rw [Lp.norm_def,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hw t ht),
    ← eLpNorm_congr_ae (he t ht),ENNReal.toReal_rpow,ENNReal.toReal_rpow,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h0.le (hP.finite t ht).ne)
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 (hP'.finite t ht).ne)) hb

end Interpolation

end Curvature.Connection.Temporal
