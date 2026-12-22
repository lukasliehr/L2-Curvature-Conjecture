import Curvature.ReferenceLapse.Differentiated.Chart
import Curvature.ReferenceLapse.Differentiated.Path
import Curvature.ReferenceLapse.Differentiated.Source
import Curvature.ReferenceLapse.Low.Leaf

/-!
# The differentiated lapse bounds on one leaf

For `st:reference-lapse:differentiated:estimates`. The current and the source are quadratic in `η`,
with the exponents `(3,2)` and `(6,2)` for `s` and the pointwise bound of `dn` for `A`. The energy
bound of `Differentiated.Energy`, the cubic bound of `Differentiated.Chart` and the quotient lemma
give the bounds for `w` and `w/n`. The constants depend on `Λ` only.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open GlobalChart (sobolevFactor)
open Green.LogLapse (K dK P R continuous_K continuous_R continuous_P)
open Harmonic (X laplacian volumeMeasure)
open MetricWeights (Comparable)
open NormalEquation (second current source lapseRate smooth_lapse smooth_rate smooth_second
  rate_equation)
open Optical.AngularGeometry (NormalSlab)
open Sobolev (ScalarEnergy classicalGradient)
open Tensor (ofFormField)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The constant of the energy bound for `w`. -/
def rateFactor (Λ : ℝ) : ℝ :=
  2 * supFactor Λ + 2 * sobolevFactor Λ ^ 2 * (gradientFactor Λ + 1)

/-- The constant of the cubic bound for `dw`. -/
def cubicFactor (Λ : ℝ) : ℝ :=
  chartFactor * (sobolevFactor Λ ^ 3 * rateFactor Λ +
    2 * sobolevFactor Λ * (gradientFactor Λ + 1) + 2 * sobolevFactor Λ * supFactor Λ)

/-- The bounds for the rate `w` and the quotient `w/n` on a leaf with the global chart `c`. -/
structure RateBounds {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    (hg : IsRiemannian I g) (c : Diffeomorph I I M X ∞) (n w : M → ℝ) (Λ η : ℝ) : Prop where
  gradient : eLpNorm (hg.differentialNorm w) 2 (volumeMeasure hg) ≤
    ENNReal.ofReal (rateFactor Λ * η ^ 2)
  six : eLpNorm w 6 (volumeMeasure hg) ≤
    ENNReal.ofReal (sobolevFactor Λ * (rateFactor Λ * η ^ 2))
  flat : eLpNorm (classicalGradient (w ∘ c.symm)) 2 volume ≤
    ENNReal.ofReal (Λ ^ (5/4:ℝ) * (rateFactor Λ * η ^ 2))
  quotient : eLpNorm (hg.differentialNorm fun x => w x / n x) 2 (volumeMeasure hg) ≤
    ENNReal.ofReal ((2 + 4 * (sobolevFactor Λ * supFactor Λ)) * (rateFactor Λ * η ^ 2))
  cubic : ∀ y : Diffeomorph I I M X ∞, Close g y →
    eLpNorm (hg.differentialNorm fun x => w x / n x) 3 (volumeMeasure hg) ≤
      ENNReal.ofReal ((2 * cubicFactor Λ + 4 * (sobolevFactor Λ * supFactor Λ * rateFactor Λ)) *
        η ^ 2)

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {D : NormalSlab J X M} {t Λ η : ℝ}

theorem rateFactor_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ rateFactor Λ := by
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  unfold rateFactor
  positivity

theorem cubicFactor_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ cubicFactor Λ := by
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hE₀ := rateFactor_nonneg hΛ
  have hC₀ := chartFactor_nonneg
  unfold cubicFactor
  positivity

/-- The norms of the current and the source are quadratic in the size. -/
theorem source_bounds (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η) (hv : D.Vacuum) (hm : D.Maximal)
    (ht : t ∈ J.carrier)
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η)
    (L : LeafBounds (D.riemannian t ht) (NormalEquation.lapse D t) (ofFormField (second D t)) Λ η) :
    let hG := D.riemannian t ht
    let α := fun x => 2 * (K hG (ofFormField (second D t)) x *
      hG.differentialNorm (NormalEquation.lapse D t) x)
    let s := fun x => source D ht x
    (MemLp α 2 (volumeMeasure hG) ∧
      N (volumeMeasure hG) 2 α ≤ 2 * supFactor Λ * η ^ 2) ∧
    (MemLp α 3 (volumeMeasure hG) ∧
      N (volumeMeasure hG) 3 α ≤ 2 * sobolevFactor Λ * supFactor Λ * η ^ 2) ∧
    (MemLp s (6/5) (volumeMeasure hG) ∧
      N (volumeMeasure hG) (6/5) s ≤ 2 * sobolevFactor Λ * (gradientFactor Λ + 1) * η ^ 2) ∧
    (MemLp s (3/2) (volumeMeasure hG) ∧
      N (volumeMeasure hG) (3/2) s ≤ 2 * sobolevFactor Λ * (gradientFactor Λ + 1) * η ^ 2) := by
  intro hG α s
  have hk := smooth_second (D := D) ht
  have hn := smooth_lapse (D := D) ht
  set k := K hG (ofFormField (second D t)) with hkdef
  set d := hG.differentialNorm (NormalEquation.lapse D t)
  set S := sobolevFactor Λ
  set G := gradientFactor Λ
  set F := supFactor Λ
  have hS₁ : 1 ≤ S := one_le_sobolev hΛ
  have hS₀ : 0 ≤ S := zero_le_one.trans hS₁
  have hG₀ : 0 ≤ G := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ F := zero_le_one.trans (one_le_supFactor hΛ)
  have hR : eLpNorm (R hG) 2 (volumeMeasure hG) ≤ ENNReal.ofReal η := le_self_add.trans hb
  have hK : eLpNorm k 2 (volumeMeasure hG) ≤ ENNReal.ofReal η :=
    (tensorH1_bounds hG _).1.trans (le_add_self.trans hb)
  have ck : Continuous k := continuous_K hG hk
  have cd : Continuous d := hG.continuous_differentialNorm (hn.of_le (by simp))
  have cR : Continuous (R hG) := continuous_R hG
  have cP : Continuous (P hG (NormalEquation.lapse D t)) := continuous_P hG hn
  have k₀ (x : M) : 0 ≤ k x := Real.sqrt_nonneg _
  have d₀ (x : M) : 0 ≤ d x := hG.differentialNorm_nonneg _ x
  have R₀ (x : M) : 0 ≤ R hG x := Real.sqrt_nonneg _
  have P₀ (x : M) : 0 ≤ P hG (NormalEquation.lapse D t) x := Real.sqrt_nonneg _
  have cα : Continuous α := (ck.mul cd).const_mul 2
  have cs : Continuous s := source_continuous ht hv hm
  have m₂ : MemLp k 2 (volumeMeasure hG) :=
    ⟨ck.aestronglyMeasurable,hK.trans_lt ENNReal.ofReal_lt_top⟩
  have m₆ : MemLp k 6 (volumeMeasure hG) :=
    ⟨ck.aestronglyMeasurable,L.second_six.trans_lt ENNReal.ofReal_lt_top⟩
  have b₆ := N_le (mul_nonneg hS₀ h₀) L.second_six
  obtain ⟨m₃,b₃⟩ := N_three m₂ m₆ (mul_nonneg hS₀ h₀)
    ((N_le h₀ hK).trans (le_mul_of_one_le_left h₀ hS₁)) b₆
  have hα (x : M) : |α x| ≤ 2 * (F * η) * |k x| := by
    rw [abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (k₀ x) (d₀ x))),abs_of_nonneg (k₀ x)]
    calc
      _ ≤ 2 * (k x * (F * η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.sup x) (k₀ x)) zero_le_two
      _ = _ := by ring
  have hFη : 0 ≤ 2 * (F * η) := by positivity
  have a₂ := eLpNorm_scale hFη hα hK
  have a₃ := eLpNorm_scale hFη hα ((eLpNorm_eq m₃).trans_le (ENNReal.ofReal_le_ofReal b₃))
  have hq := eLpNorm_sum_le (c := fun x => P hG (NormalEquation.lapse D t) x + R hG x)
    cP.aestronglyMeasurable cR.aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (add_nonneg (P₀ x) (R₀ x))).le) L.hessian hR (by positivity) h₀
  have mq : MemLp (fun x => P hG (NormalEquation.lapse D t) x + R hG x) 2 (volumeMeasure hG) :=
    ⟨(cP.add cR).aestronglyMeasurable,hq.trans_lt ENNReal.ofReal_lt_top⟩
  have bq := N_le (by positivity) hq
  have hs (x : M) : |s x| ≤ 2 * |k x * (P hG (NormalEquation.lapse D t) x + R hG x)| := by
    rw [abs_of_nonneg (mul_nonneg (k₀ x) (add_nonneg (P₀ x) (R₀ x)))]
    exact source_length ht x ⟨one_half_pos.le.trans (L.range x).1,(L.range x).2⟩
  have key {p q : ℝ≥0∞} (hp : p⁻¹ + 2⁻¹ = q⁻¹) (mp : MemLp k p (volumeMeasure hG))
      (bp : N (volumeMeasure hG) p k ≤ S * η) : MemLp s q (volumeMeasure hG) ∧
      N (volumeMeasure hG) q s ≤ 2 * S * (G + 1) * η ^ 2 := by
    obtain ⟨h₁,h₂⟩ := N_mul hp mp mq
    have h₃ := h₂.trans (mul_le_mul bp bq (N_nonneg _) (mul_nonneg hS₀ h₀))
    have h₄ := eLpNorm_scale zero_le_two hs
      ((eLpNorm_eq h₁).trans_le (ENNReal.ofReal_le_ofReal h₃))
    refine ⟨⟨cs.aestronglyMeasurable,h₄.trans_lt ENNReal.ofReal_lt_top⟩,
      (N_le (by positivity) h₄).trans_eq (by ring)⟩
  have t₁ : ENNReal.HolderTriple 3 2 (6/5) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have t₂ : ENNReal.HolderTriple 6 2 (3/2) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact ⟨⟨⟨cα.aestronglyMeasurable,a₂.trans_lt ENNReal.ofReal_lt_top⟩,
      (N_le (by positivity) a₂).trans_eq (by ring)⟩,
    ⟨⟨cα.aestronglyMeasurable,a₃.trans_lt ENNReal.ofReal_lt_top⟩,
      (N_le (by positivity) a₃).trans_eq (by ring)⟩,
    key t₁.inv_add_inv_eq_inv m₃ b₃,key t₂.inv_add_inv_eq_inv m₆ b₆⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The length of the gradient of a smooth function, in the notation of the quotient lemma. -/
theorem gradientLength_differential {g : BilinearField I M} (hg : IsRiemannian I g) {f : M → ℝ}
    (hf : ContMDiff I ℝ₀ ∞ f) :
    Elliptic.ReferenceLapse.gradientLength hg f = hg.differentialNorm f :=
  funext fun x => (Elliptic.ReferenceLapse.gradientLength_eq hg hf x).trans
    (GlobalChart.differentialLength_eq hg f x)

/-- The bounds for the rate and the quotient on one leaf of a maximal vacuum slab. -/
theorem rate_bounds (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η) (hη : η ≤ 1) (hv : D.Vacuum) (hm : D.Maximal)
    (ht : t ∈ J.carrier) (c : Diffeomorph I I M X ∞)
    (hc : Comparable (GlobalChart.metric (D.h t) c) Λ)
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η)
    (L : LeafBounds (D.riemannian t ht) (NormalEquation.lapse D t) (ofFormField (second D t)) Λ η)
    {u : ScalarEnergy} (hu : ⇑(ScalarEnergy.value u) =ᵐ[volume] lapseRate D t ∘ c.symm) :
    RateBounds (D.riemannian t ht) c (NormalEquation.lapse D t) (lapseRate D t) Λ η := by
  have hG := D.riemannian t ht
  have hw : ContMDiff I ℝ₀ ∞ (lapseRate D t) := smooth_rate ht
  have hn : ContMDiff I ℝ₀ ∞ (NormalEquation.lapse D t) := smooth_lapse ht
  obtain ⟨⟨mα,bα⟩,⟨mα₃,bα₃⟩,⟨ms,bs⟩,⟨ms₃,bs₃⟩⟩ := source_bounds hΛ h₀ hv hm ht hb L
  obtain ⟨mw,md,hs,hf⟩ := energy_leaf hG c hΛ hc hw hu
  have hr (x : M) : D.n (t,x) ∈ Icc (0:ℝ) 1 :=
    ⟨one_half_pos.le.trans (L.range x).1,(L.range x).2⟩
  have hl (x : M) := current_length ht x (hr x)
  have hS₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans hS₁
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₁ : 1 ≤ supFactor Λ := one_le_supFactor hΛ
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans hF₁
  have hE₀ := rateFactor_nonneg hΛ
  have hC₀ := cubicFactor_nonneg hΛ
  have hsq : η ^ 2 ≤ 1 := pow_le_one₀ h₀ hη
  have hη₂ : 0 ≤ η ^ 2 := sq_nonneg η
  have b₂ : N (volumeMeasure hG) 2 (hG.differentialNorm (lapseRate D t)) ≤
      rateFactor Λ * η ^ 2 := by
    refine (rate_energy c hΛ hc hS₀ hw mw md hs (current_regular ht)
      (fun x => (Real.sqrt_nonneg _).trans (hl x))
      (fun f x => (DivCurl.differential_bound hG f x _).trans
        (mul_le_mul_of_nonneg_left (hl x) (hG.differentialNorm_nonneg _ x))) mα ms
      (fun x => sq_nonneg _) fun x => rate_equation ht x hv hm).trans
        ((add_le_add bα (mul_le_mul_of_nonneg_left bs hS₀)).trans_eq ?_)
    unfold rateFactor
    ring
  have b₆ : N (volumeMeasure hG) 6 (lapseRate D t) ≤
      sobolevFactor Λ * (rateFactor Λ * η ^ 2) :=
    hs.trans (mul_le_mul_of_nonneg_left b₂ hS₀)
  have e₂ := (eLpNorm_eq md).trans_le (ENNReal.ofReal_le_ofReal b₂)
  have e₆ := (eLpNorm_eq mw).trans_le (ENNReal.ofReal_le_ofReal b₆)
  have cd : Continuous (hG.differentialNorm (NormalEquation.lapse D t)) :=
    hG.continuous_differentialNorm (hn.of_le (by simp))
  have dn (p : ℝ≥0∞) (hp : 2 ≤ p) : eLpNorm (hG.differentialNorm (NormalEquation.lapse D t)) p
      (volumeMeasure hG) ≤ ENNReal.ofReal (supFactor Λ * η) :=
    eLpNorm_between cd.aestronglyMeasurable hp
      (L.gradient.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left h₀ hF₁)))
      (.of_forall fun x => (abs_of_nonneg (hG.differentialNorm_nonneg _ x)).trans_le (L.sup x))
  have hq : ContMDiff I ℝ₀ ∞ (lapseRate D t / NormalEquation.lapse D t) :=
    hw.div₀ hn fun x => (one_half_pos.trans_le (L.range x).1).ne'
  obtain ⟨q₁,q₂,-⟩ := Elliptic.ReferenceLapse.quotient hG (EuclideanSpace.basisFun (Fin 3) ℝ) hn hw
    fun x => (L.range x).1
  rw [gradientLength_differential hG hq,gradientLength_differential hG hw,
    gradientLength_differential hG hn] at q₁ q₂
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have h₄ : (4:ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  have hX : 0 ≤ sobolevFactor Λ * (rateFactor Λ * η ^ 2) := by positivity
  have hY : 0 ≤ supFactor Λ * η := by positivity
  have hZ : sobolevFactor Λ * (rateFactor Λ * η ^ 2) * (supFactor Λ * η) ≤
      sobolevFactor Λ * supFactor Λ * rateFactor Λ * η ^ 2 := by
    calc
      _ = (sobolevFactor Λ * supFactor Λ * rateFactor Λ * η ^ 2) * η := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hη
  refine ⟨e₂,e₆,?_,?_,?_⟩
  · refine (hf.trans (mul_le_mul_right e₂ _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  · refine (q₁.trans (add_le_add (mul_le_mul_right e₂ _) (mul_le_mul_right
      (mul_le_mul' e₆ (dn 3 (by norm_num))) _))).trans ?_
    rw [← ENNReal.ofReal_mul hX,h₂,h₄,← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_four,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [hZ]
  · intro y hy
    have ck : Continuous fun x => K hG (ofFormField (second D t)) x ^ 2 :=
      (continuous_K hG (smooth_second ht)).pow 2
    have mV : MemLp (fun x => K hG (ofFormField (second D t)) x ^ 2) 2 (volumeMeasure hG) :=
      ⟨ck.aestronglyMeasurable,L.square.trans_lt ENNReal.ofReal_lt_top⟩
    have bV := N_le (by positivity) L.square
    have t₂ : ENNReal.HolderTriple 2 6 (3/2) :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    obtain ⟨m₁,n₁⟩ := N_mul t₂.inv_add_inv_eq_inv mV mw
    have cs := source_continuous ht hv hm
    have h₁ : (1:ℝ≥0∞) ≤ 3/2 := by
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
    have mf := m₁.sub ms₃
    have nf := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨m₁.2,ms₃.2⟩).ne
      (eLpNorm_sub_le m₁.1 ms₃.1 h₁)
    rw [ENNReal.toReal_add m₁.2.ne ms₃.2.ne] at nf
    obtain ⟨m₃,n₃⟩ := chart_cubic hG hy hw md (current_regular ht) hl mα₃
      ((ck.mul hw.continuous).sub cs) mf fun x => by
        have he := rate_equation ht x hv hm
        change _ = K hG (ofFormField (second D t)) x ^ 2 * lapseRate D t x - source D ht x - _
        have hV : NormalEquation.potential D ht x = K hG (ofFormField (second D t)) x ^ 2 := rfl
        rw [hV] at he
        linarith only [he]
    have b₃ : N (volumeMeasure hG) 3 (hG.differentialNorm (lapseRate D t)) ≤
        cubicFactor Λ * η ^ 2 := by
      have p₁ := n₁.trans (mul_le_mul bV b₆ (N_nonneg _) (by positivity))
      have p₂ : sobolevFactor Λ ^ 2 * η ^ 2 * (sobolevFactor Λ * (rateFactor Λ * η ^ 2)) ≤
          sobolevFactor Λ ^ 3 * rateFactor Λ * η ^ 2 := by
        calc
          _ = (sobolevFactor Λ ^ 3 * rateFactor Λ * η ^ 2) * η ^ 2 := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hsq
      have p₃ := nf.trans (add_le_add (p₁.trans p₂) bs₃)
      refine n₃.trans ?_
      unfold cubicFactor
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_add p₃ bα₃).trans_eq (by ring)) chartFactor_nonneg
    have e₃ := (eLpNorm_eq m₃).trans_le (ENNReal.ofReal_le_ofReal b₃)
    refine (q₂.trans (add_le_add (mul_le_mul_right e₃ _) (mul_le_mul_right
      (mul_le_mul' e₆ (dn 6 (by norm_num))) _))).trans ?_
    rw [← ENNReal.ofReal_mul hX,h₂,h₄,← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_four,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [hZ]

end Curvature.ReferenceLapse
