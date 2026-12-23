import Curvature.Elliptic.Flat.Inverse

/-!
# Potentials of curl-free fields

For `st:a25-leaf-inverse:sobolev`. A curl-free field `Z ∈ L^p` with `1 < p < 3` equals `T_p Z`.
On tests `T_p` is the gradient of a potential, which fractional integration bounds in
`L^(3p/(3-p))`. The extension of this potential by density has the weak gradient `Z`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Distributions
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.CZ Elliptic.Flat
open Sobolev (axis HasWeakGradient testD_cons testD_nil)
open Sobolev.Homogeneous (Test)

/-- The Sobolev exponent `3p / (3 - p)`. -/
@[irreducible] def gain (p : ℝ) : ℝ := 3*p / (3-p)

/-- The factor of the potential estimate. -/
def gainCost (p : ℝ) : ℝ := 3 * max (scalarCost (gain p)) 0

theorem gainCost_nonneg (p : ℝ) : 0 ≤ gainCost p := mul_nonneg zero_le_three (le_max_right _ _)

section Exponent

variable {p : ℝ}

theorem gain_range (hp : 1 < p) (hp' : p < 3) : 3/2 < gain p ∧ source (gain p) = p := by
  have h : 0 < 3 - p := by linarith
  have h₁ : 3/2 < gain p := by
    rw [gain,lt_div_iff₀ h]
    linarith
  refine ⟨h₁,?_⟩
  have h₂ : 3 + gain p ≠ 0 := by linarith
  rw [source,div_eq_iff h₂,gain]
  field_simp
  ring

/-- The values used by the text. -/
theorem gain_values : gain 2 = 6 ∧ gain (3/2) = 3 ∧ gain (14/9) = 42/13 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [gain]

end Exponent

section Tests

variable {U : X → ℝ} {G : Field}

/-- The weak gradient tested with ordinary compact smooth functions. -/
theorem hasWeakGradient_iff (hU : LocallyIntegrable U volume) (hG : LocallyIntegrable G volume) :
    HasWeakGradient ⊤ U G ↔ ∀ (a : Fin 3) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, G x a * φ x = -∫ x, U x * D a φ x := by
  have he (a : Fin 3) (φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ)) :
      ((∫ x, φ x • G x a) = ((-1 : ℝ) ^ [(axis a : X)].length) •
        ∫ x, Sobolev.testD [axis a] φ x • U x) ↔ ∫ x, G x a * φ x = -∫ x, U x * D a φ x := by
    simp only [smul_eq_mul,List.length_singleton,pow_one,neg_one_mul,testD_cons,testD_nil,D,
      mul_comm]
  constructor
  · intro h a φ hφ hk
    exact (he a ⟨φ,hφ,hk,subset_univ _⟩).mp ((h.2 a).equation _)
  · intro h
    have hU' := hU.locallyIntegrableOn univ
    refine ⟨hU',fun a => ⟨hU',?_,fun φ => (he a φ).mpr (h a φ φ.contDiff φ.hasCompactSupport)⟩⟩
    have hm := (EuclideanSpace.proj a : X →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hG.aestronglyMeasurable
    exact (hG.mono hm (.of_forall fun x => PiLp.norm_apply_le (G x) a)).locallyIntegrableOn _

theorem weak_equation (h : HasWeakGradient ⊤ U G) (a : Fin 3) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∫ x, G x a * φ x = -∫ x, U x * D a φ x := by
  have he := (h.2 a).equation ⟨φ,hφ,hk,subset_univ _⟩
  simp only [smul_eq_mul,List.length_singleton,pow_one,neg_one_mul,testD_cons,testD_nil,
    mul_comm] at he
  exact he

theorem weak_integrable (h : HasWeakGradient ⊤ U G) : LocallyIntegrable G volume := by
  have hc (a : Fin 3) : LocallyIntegrable (fun x => G x a) volume :=
    locallyIntegrableOn_univ.mp (h.2 a).target
  have hm : AEStronglyMeasurable (fun x => (G x).ofLp) volume :=
    (aemeasurable_pi_lambda _ fun a =>
      (hc a).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hs : LocallyIntegrable (fun x => ∑ a, |G x a|) volume :=
    locallyIntegrable_finsetSum _ fun a _ => (hc a).mono (hc a).aestronglyMeasurable.norm
      (.of_forall fun x => (abs_abs (G x a)).le)
  refine hs.mono ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_aestronglyMeasurable hm)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,by
    simp only [Fin.sum_univ_three,Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (G x 0)) (abs_nonneg (G x 1)),
      mul_nonneg (abs_nonneg (G x 0)) (abs_nonneg (G x 2)),
      mul_nonneg (abs_nonneg (G x 1)) (abs_nonneg (G x 2))]⟩

/-- Weak gradients are curl-free. -/
theorem weak_curlFree (h : HasWeakGradient ⊤ U G) : CurlFree G := by
  intro a c φ hφ hk
  rw [weak_equation h c (D_smooth a hφ) (D_support a hk),
    weak_equation h a (D_smooth c hφ) (D_support c hk),D_comm hφ c a]

end Tests

section Bound

variable {p : ℝ} {B : Field} (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
include hB hk

/-- The bound of the potential on tests. -/
theorem fieldPotential_bound (hp : 1 < p) (hp' : p < 3) :
    eLpNorm (fieldPotential B) (ENNReal.ofReal (gain p)) volume ≤
      ENNReal.ofReal (gainCost p) * eLpNorm B (ENNReal.ofReal p) volume := by
  obtain ⟨h₁,h₂⟩ := gain_range hp hp'
  have hs (a : Fin 3) := potential_smooth (component_smooth hB a) (component_support hk a)
  have hb (a : Fin 3) : eLpNorm (D a (potential fun y => B y a)) (ENNReal.ofReal (gain p)) volume ≤
      ENNReal.ofReal (max (scalarCost (gain p)) 0) * eLpNorm B (ENNReal.ofReal p) volume := by
    have h := scalar_bound h₁ (component_smooth hB a) (component_support hk a)
    rw [h₂] at h
    refine (eLpNorm_mono fun x => ?_).trans (h.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (eLpNorm_mono fun x => PiLp.norm_apply_le (B x) a)))
    exact PiLp.norm_apply_le (grad (potential fun y => B y a) x) a
  have he : fieldPotential B = ∑ a, D a (potential fun y => B y a) := by
    funext x
    exact (Finset.sum_apply _ _ _).symm
  rw [he]
  refine (eLpNorm_sum_le (fun a _ => (D_smooth a (hs a)).continuous.aestronglyMeasurable)
    (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
  refine (Finset.sum_le_sum fun a _ => hb a).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,gainCost,
    ENNReal.ofReal_mul zero_le_three,ENNReal.ofReal_ofNat,mul_assoc]
  rfl

theorem fieldPotential_add {A : Field} (hA : ContDiff ℝ ∞ A) (hAk : HasCompactSupport A) :
    fieldPotential (fun x => A x + B x) = fun x => fieldPotential A x + fieldPotential B x := by
  funext x
  simp only [fieldPotential]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change D a (potential fun y => A y a + B y a) x = _
  rw [potential_add (component_smooth hA a) (component_support hAk a) (component_smooth hB a)
      (component_support hk a),
    D_add (potential_smooth (component_smooth hA a) (component_support hAk a))
      (potential_smooth (component_smooth hB a) (component_support hk a))]

theorem fieldPotential_smul (c : ℝ) :
    fieldPotential (fun x => c • B x) = fun x => c • fieldPotential B x := by
  funext x
  simp only [fieldPotential,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change D a (potential fun y => c • B y a) x = _
  rw [potential_smul,
    D_const_smul c (potential_smooth (component_smooth hB a) (component_support hk a))]

end Bound

section Operator

variable {p : ℝ} (hp : 1 < p) (hp' : p < 3)
include hp hp'

theorem fieldPotential_mem (B : Test X) :
    MemLp (fieldPotential B) (ENNReal.ofReal (gain p)) volume :=
  ⟨(fieldPotential_smooth B.contDiff B.hasCompactSupport).continuous.aestronglyMeasurable,
    (fieldPotential_bound B.contDiff B.hasCompactSupport hp hp').trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (B.continuous.memLp_of_hasCompactSupport B.hasCompactSupport).2)⟩

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (gain p))]

/-- The potential on tests. -/
def potentialMap : Test X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal (gain p)) (volume : Measure X) where
  toFun B := (fieldPotential_mem hp hp' B).toLp _
  map_add' A B := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (fieldPotential_add B.contDiff B.hasCompactSupport
      A.contDiff A.hasCompactSupport))
  map_smul' c B := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (fieldPotential_smul B.contDiff B.hasCompactSupport c))

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (gain p))] in
theorem potentialMap_ae (B : Test X) : ⇑(potentialMap hp hp' B) =ᵐ[volume] fieldPotential B :=
  (fieldPotential_mem hp hp' B).coeFn_toLp

theorem potentialMap_bound (B : Test X) :
    ‖potentialMap hp hp' B‖ ≤ gainCost p * ‖testLp X p B‖ := by
  have hb := fieldPotential_bound B.contDiff B.hasCompactSupport hp hp'
  rw [← testLp_norm B,← Lp.enorm_toLp (fieldPotential_mem hp hp' B)] at hb
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (gainCost_nonneg p),toReal_enorm,
    toReal_enorm] at hn

/-- The potential of the divergence of a field in `L^p`. -/
def W : Lp X (ENNReal.ofReal p) (volume : Measure X) →L[ℝ]
    Lp ℝ (ENNReal.ofReal (gain p)) (volume : Measure X) := extend (potentialMap hp hp') p

theorem W_bound (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) :
    ‖W hp hp' B‖ ≤ gainCost p * ‖B‖ := extend_bound (potentialMap_bound hp hp') B

theorem W_test (B : Test X) : ⇑(W hp hp' (testLp X p B)) =ᵐ[volume] fieldPotential B := by
  rw [W,extend_test (potentialMap_bound hp hp')]
  exact potentialMap_ae hp hp' B

/-- The weak gradient of the potential is the divergence source. -/
theorem W_weak (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) (a : Fin 3) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∫ x, T hp B x a * φ x = -∫ x, W hp hp' B x * D a φ x := by
  have hc : IsClosed {B : Lp X (ENNReal.ofReal p) (volume : Measure X) |
      ∫ x, T hp B x a * φ x = -∫ x, W hp hp' B x * D a φ x} :=
    isClosed_eq ((entry_continuous a hφ.continuous hk).comp (T hp).continuous)
      ((scalar_continuous (D_smooth a hφ) (D_support a hk)).comp (W hp hp').continuous).neg
  refine testLp_dense.induction (fun h hh => ?_) hc B
  obtain ⟨f,rfl⟩ := hh
  have h₁ : ∫ x, T hp (testLp X p f) x a * φ x = ∫ x, field f x a * φ x :=
    integral_congr_ae ((T_test hp f).mono fun x hx => by dsimp only; rw [hx])
  have h₂ : ∫ x, W hp hp' (testLp X p f) x * D a φ x = ∫ x, fieldPotential f x * D a φ x :=
    integral_congr_ae ((W_test hp hp' f).mono fun x hx => by dsimp only; rw [hx])
  rw [h₁,h₂,parts (fieldPotential_smooth f.contDiff f.hasCompactSupport) hφ hk,neg_neg]
  rfl

end Operator

/-- Every curl-free field of `L^p` is the weak gradient of a function in `L^(3p/(3-p))`. -/
theorem exists_potential {p : ℝ} (hp : 1 < p) (hp' : p < 3) {Z : Field}
    (hZ : MemLp Z (ENNReal.ofReal p) volume) (hc : CurlFree Z) :
    ∃ w : X → ℝ, MemLp w (ENNReal.ofReal (gain p)) volume ∧
      eLpNorm w (ENNReal.ofReal (gain p)) volume ≤
        ENNReal.ofReal (gainCost p) * eLpNorm Z (ENNReal.ofReal p) volume ∧
      HasWeakGradient ⊤ w Z := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  haveI : Fact (1 ≤ ENNReal.ofReal (gain p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (by linarith [(gain_range hp hp').1])⟩
  set B := hZ.toLp Z
  have hB : ⇑B =ᵐ[volume] Z := hZ.coeFn_toLp
  have hn : MemLp (fun x => -T hp B x) (ENNReal.ofReal p) volume := (Lp.memLp _).neg
  have hT : ⇑(T hp B) =ᵐ[volume] Z := by
    have h := curl_uniqueness hp hp hZ hn ?_ (hc.add (T_curl hp B).neg hp.le hp.le hZ hn)
    · filter_upwards [h] with x hx
      exact (add_neg_eq_zero.mp hx).symm
    · intro φ hφ hk
      change pair _ φ = _
      rw [pair_add hφ hk hp.le hp.le hZ hn,pair_neg,
        show pair (T hp B) φ = pair B φ from T_divergence hp B φ hφ hk,pair_congr hB]
      simp
  refine ⟨W hp hp' B,Lp.memLp _,?_,?_⟩
  · have h := W_bound hp hp' B
    rw [← Lp.enorm_def,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (gainCost_nonneg p),ofReal_norm,Lp.enorm_toLp hZ]
  · refine (hasWeakGradient_iff ((Lp.memLp _).locallyIntegrable Fact.out)
      (hZ.locallyIntegrable Fact.out)).mpr fun a φ hφ hk => ?_
    rw [← W_weak hp hp' B a hφ hk]
    exact integral_congr_ae (hT.symm.mono fun x hx => by dsimp only; rw [hx])

end Curvature.LeafInverse
