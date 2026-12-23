import Curvature.Aggregation.PhaseTransport.Slots
import Curvature.Optical.FixedFace.Broad.Observer

/-!
# Lengths and operator norms in the observer metric

For Lemmas `st:fd136-5:transport-coefficients` and `st:a19-cap-products:ray`. The spacetime metric
and the observer metric differ by a sign in the time component. Hence `|g(X,·)| = |X|`, and an
endomorphism and its adjoint for `g` have the same operator norm. A slot action of B costs the
operator norm of B in each slot, and the length of a product of covectors is the product of the
lengths.
-/

open Finset Function Module
open scoped ContDiff Manifold
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open AngularGeometry
open Aggregation.PhaseTransport (cx cx_apply metricAdjoint metricAdjoint_pair metric_invertible
  prodCov prodCov_apply slotSum)
open FixedFace (vsize_nonneg vsize_smul)
open PhaseSlab (size vsize observer observer_split observerBasis observerBasis_ortho size_sq
  size_nonneg vsize_sq vsize_flat metric_slice)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    {p : ℝ × M} {r : ℕ}

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hp : p.1 ∈ J.carrier)
include hp

/-- Cauchy's inequality for the values of a tensor in the observer metric. -/
theorem value_le (F : (ℝ × E) [×r]→L[ℝ] V) (m : Fin r → ℝ × E) :
    ‖F m‖ ≤ size D p F * ∏ i, vsize D p (m i) := by
  have hb := observerBasis_ortho D hp
  set b := observerBasis D p
  have h₀ : F m = ∑ x : Fin r → Fin 4, (∏ i, b.repr (m i) (x i)) • F fun i => b (x i) := by
    conv_lhs => rw [show m = fun i => ∑ a, b.repr (m i) a • b a from
      funext fun i => (b.sum_repr (m i)).symm,F.map_sum]
    exact sum_congr rfl fun x _ =>
      F.map_smul_univ (fun i => b.repr (m i) (x i)) fun i => b (x i)
  have h₁ : ∑ x : Fin r → Fin 4, (∏ i, b.repr (m i) (x i)) ^ 2 =
      (∏ i, vsize D p (m i)) ^ 2 := by
    rw [← prod_pow]
    calc
      _ = ∏ i, ∑ a, b.repr (m i) a ^ 2 := by
        rw [prod_univ_sum,Fintype.piFinset_univ]
        exact sum_congr rfl fun x _ => (prod_pow _ _ _).symm
      _ = _ := prod_congr rfl fun i _ => by
        rw [vsize_sq D hp]
        exact (hb.squared (m i)).symm
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (size_nonneg D F)
    (prod_nonneg fun i _ => vsize_nonneg D _))).mp ?_
  rw [mul_pow,size_sq D hp hb,← h₁,h₀,mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
    (sum_congr rfl fun x _ => norm_smul _ _)) 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_
  simp only [Real.norm_eq_abs,sq_abs]

omit [InnerProductSpace ℝ V] [NormedAddCommGroup V]

/-- The observer length of the covector `g(X,·)` is the length of X. -/
theorem size_metric (X : ℝ × E) : size D p (one (D.metric p X)) = vsize D p X := by
  have h : D.metric p X = observer D p (-X.1,X.2) := ContinuousLinearMap.ext fun Y => by
    rw [metric_slice,observer_split D hp]
    ring
  have h' : vsize D p (-X.1,X.2) = vsize D p X := congrArg Real.sqrt (by
    rw [observer_split D hp,observer_split D hp]
    ring)
  rw [h,← vsize_flat D hp,h']

theorem metric_le (X Y : ℝ × E) : |D.metric p X Y| ≤ vsize D p X * vsize D p Y := by
  have h := value_le D hp (one (D.metric p X)) ![Y]
  rw [size_metric D hp,Fin.prod_univ_one] at h
  exact h

/-- The length of the metric dual of a covector. -/
theorem vsize_dual [IsManifold 𝓘(ℝ,E) ∞ M] (a : (ℝ × E) →L[ℝ] ℝ) :
    vsize D p (D.sharp p a) = size D p (one a) := by
  rw [← size_metric D hp]
  exact congrArg (fun a => size D p (one a)) ((metric_invertible hp).self_apply_inverse a)

end Values

section Operators

variable (p) in
/-- The operator norm of an endomorphism for the observer metric. -/
def opSize (B : (ℝ × E) →L[ℝ] (ℝ × E)) : ℝ :=
  sSup ((fun X => vsize D p (B X)) '' {X | vsize D p X ≤ 1})

variable {D} {B : (ℝ × E) →L[ℝ] (ℝ × E)} {c : ℝ}

theorem opSize_nonneg : 0 ≤ opSize D p B := Real.sSup_nonneg (by
  rintro _ ⟨X,-,rfl⟩
  exact vsize_nonneg D _)

theorem opSize_le (hc : 0 ≤ c) (h : ∀ X, vsize D p (B X) ≤ c * vsize D p X) :
    opSize D p B ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨X,hX,rfl⟩
  exact (h X).trans (mul_le_of_le_one_right hc hX)

variable (D) (hp : p.1 ∈ J.carrier)
include hp

private theorem hilbert_schmidt (B : (ℝ × E) →L[ℝ] (ℝ × E)) (X : ℝ × E) :
    vsize D p (B X) ≤ size D p (two ((observer D p).comp B)) * vsize D p X := by
  rcases (vsize_nonneg D (p := p) (B X)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (size_nonneg D _) (vsize_nonneg D X)
  · have h1 := value_le D hp (two ((observer D p).comp B)) ![X,B X]
    rw [Fin.prod_univ_two] at h1
    have h2 : two ((observer D p).comp B) ![X,B X] = vsize D p (B X) ^ 2 := by
      rw [vsize_sq D hp]
      rfl
    rw [h2,Real.norm_of_nonneg (sq_nonneg _)] at h1
    refine le_of_mul_le_mul_right ?_ h
    calc
      _ = vsize D p (B X) ^ 2 := (sq _).symm
      _ ≤ size D p (two ((observer D p).comp B)) * (vsize D p X * vsize D p (B X)) := h1
      _ = _ := (mul_assoc _ _ _).symm

theorem le_opSize (B : (ℝ × E) →L[ℝ] (ℝ × E)) (X : ℝ × E) :
    vsize D p (B X) ≤ opSize D p B * vsize D p X := by
  have hb : BddAbove ((fun X => vsize D p (B X)) '' {X | vsize D p X ≤ 1}) := by
    refine ⟨size D p (two ((observer D p).comp B)),?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact (hilbert_schmidt D hp B X).trans (mul_le_of_le_one_right (size_nonneg D _) hX)
  rcases (vsize_nonneg D (p := p) X).eq_or_lt with h | h
  · have h1 := hilbert_schmidt D hp B X
    rw [← h,mul_zero] at h1 ⊢
    exact h1
  · have h1 : vsize D p (B ((vsize D p X)⁻¹ • X)) ≤ opSize D p B := le_csSup hb ⟨_,by
      change vsize D p ((vsize D p X)⁻¹ • X) ≤ 1
      rw [vsize_smul D hp,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'],rfl⟩
    rw [map_smul,vsize_smul D hp,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h] at h1
    rwa [mul_comm]

/-- The adjoint for the spacetime metric satisfies the same bound. -/
theorem vsize_adjoint [IsManifold 𝓘(ℝ,E) ∞ M] (hc : 0 ≤ c)
    (h : ∀ X, vsize D p (B X) ≤ c * vsize D p X) (X : ℝ × E) :
    vsize D p (metricAdjoint D p B X) ≤ c * vsize D p X := by
  obtain ⟨Y,hY⟩ : ∃ Y, Y = metricAdjoint D p B X := ⟨_,rfl⟩
  rw [← hY]
  rcases (vsize_nonneg D (p := p) Y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hc (vsize_nonneg D X)
  have h' : vsize D p (-Y.1,Y.2) = vsize D p Y := congrArg Real.sqrt (by
    rw [observer_split D hp,observer_split D hp]
    ring)
  have h1 : vsize D p Y ^ 2 = D.metric p X (B (-Y.1,Y.2)) := by
    rw [← metricAdjoint_pair hp,← hY,vsize_sq D hp,metric_slice,observer_split D hp]
    ring
  refine le_of_mul_le_mul_right ?_ h0
  calc
    _ = D.metric p X (B (-Y.1,Y.2)) := by rw [← h1,sq]
    _ ≤ vsize D p X * vsize D p (B (-Y.1,Y.2)) := (le_abs_self _).trans (metric_le D hp _ _)
    _ ≤ vsize D p X * (c * vsize D p Y) :=
      mul_le_mul_of_nonneg_left ((h _).trans_eq (by rw [h'])) (vsize_nonneg D X)
    _ = _ := by ring

end Operators

section Slots

theorem size_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*}
    (s : Finset ι) (F : ι → (ℝ × E) [×r]→L[ℝ] V) :
    size D p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, size D p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,(PhaseSlab.size_eq_zero D _).mpr rfl]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (PhaseSlab.size_add D _ _).trans (add_le_add le_rfl ih)

variable (hp : p.1 ∈ J.carrier)
include hp

theorem one_squares {b : Basis (Fin 4) ℝ (ℝ × E)}
    (hb : Observer.OrthoFrame (observer D p).toBilinForm b) (f : (ℝ × E) →L[ℝ] ℝ) :
    size D p (one f) ^ 2 = ∑ a, f (b a) ^ 2 := by
  rw [size_sq D hp hb]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
  exact sq_abs _

private theorem functional_slot {b : Basis (Fin 4) ℝ (ℝ × E)}
    (hb : Observer.OrthoFrame (observer D p).toBilinForm b) (f : (ℝ × E) →L[ℝ] ℝ)
    {B : (ℝ × E) →L[ℝ] (ℝ × E)} {c : ℝ} (h : ∀ X, vsize D p (B X) ≤ c * vsize D p X) :
    ∑ a, f (B (b a)) ^ 2 ≤ c ^ 2 * ∑ a, f (b a) ^ 2 := by
  obtain ⟨s,hs⟩ : ∃ s, s = ∑ a, f (B (b a)) ^ 2 := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X, X = ∑ a, f (B (b a)) • b a := ⟨_,rfl⟩
  have h0 : 0 ≤ s := by
    rw [hs]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : f (B X) = s := by
    rw [hX,hs,map_sum,map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul,map_smul,smul_eq_mul,sq]
  have h2 : vsize D p X ^ 2 = s := by
    rw [vsize_sq D hp,hs]
    refine (hb.squared X).trans (sum_congr rfl fun a _ => ?_)
    rw [hX,b.repr_sum_self]
  have h3 : |f (B X)| ≤ size D p (one f) * (c * vsize D p X) := by
    have h4 := value_le D hp (one f) ![B X]
    rw [Fin.prod_univ_one] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (h X) (size_nonneg D _))
  rw [← hs,← one_squares D hp hb f]
  rw [h1,abs_of_nonneg h0] at h3
  rcases h0.eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  refine le_of_mul_le_mul_right ?_ h4
  calc
    s * s ≤ (size D p (one f) * (c * vsize D p X)) * (size D p (one f) * (c * vsize D p X)) :=
      mul_self_le_mul_self h0 h3
    _ = c^2 * size D p (one f) ^ 2 * vsize D p X ^ 2 := by ring
    _ = _ := by rw [h2]

/-- A covector is bounded by its values. -/
theorem covector_le {a : (ℝ × E) →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X, |a X| ≤ c * vsize D p X) : size D p (one a) ≤ c := by
  have hb := observerBasis_ortho D hp
  set b := observerBasis D p
  have h1 := one_squares D hp hb a
  obtain ⟨X,hX⟩ : ∃ X, X = ∑ i, a (b i) • b i := ⟨_,rfl⟩
  have h2 : a X = size D p (one a) ^ 2 := by
    rw [hX,h1,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,sq]
  have h3 : vsize D p X = size D p (one a) := by
    refine (sq_eq_sq₀ (vsize_nonneg D X) (size_nonneg D _)).mp ?_
    rw [vsize_sq D hp,h1]
    refine (hb.squared X).trans (sum_congr rfl fun i _ => ?_)
    rw [hX,b.repr_sum_self]
  rcases (size_nonneg D (p := p) (one a)).eq_or_lt with h4 | h4
  · rwa [← h4]
  · have h5 := (le_abs_self _).trans (h X)
    rw [h2,h3,sq] at h5
    exact le_of_mul_le_mul_right h5 h4

/-- A row of a bilinear form. -/
theorem row_size (A : Chart.Form (ℝ × E)) (X : ℝ × E) :
    size D p (one (A X)) ≤ size D p (two A) * vsize D p X := by
  refine covector_le D hp (mul_nonneg (size_nonneg D _) (vsize_nonneg D X)) fun Y => ?_
  have h := value_le D hp (two A) ![X,Y]
  rw [Fin.prod_univ_two,← mul_assoc] at h
  exact h

/-- An endomorphism in one slot costs its operator norm. -/
theorem size_slot (F : (ℝ × E) [×r]→L[ℝ] ℂ) {B : (ℝ × E) →L[ℝ] (ℝ × E)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X, vsize D p (B X) ≤ c * vsize D p X) (i : Fin r) :
    size D p (F.compContinuousLinearMap (update (fun _ => .id ℝ (ℝ × E)) i B)) ≤
      c * size D p F := by
  have hb := observerBasis_ortho D hp
  set b := observerBasis D p
  obtain ⟨Y,hY⟩ : ∃ Y : ({j // j ≠ i} → Fin 4) → Fin r → ℝ × E,
    Y = fun K j => if h : j = i then 0 else b (K ⟨j,h⟩) := ⟨_,rfl⟩
  have h1 (a : Fin 4) (K : {j // j ≠ i} → Fin 4) :
      (fun j => b ((Equiv.funSplitAt i (Fin 4)).symm (a,K) j)) = update (Y K) i (b a) := by
    funext j
    rw [Equiv.funSplitAt_symm_apply,hY]
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [update_of_ne hj]
      simp [hj]
  have h2 (a : Fin 4) (K : {j // j ≠ i} → Fin 4) :
      (F.compContinuousLinearMap (update (fun _ => .id ℝ (ℝ × E)) i B))
        (update (Y K) i (b a)) = F (update (Y K) i (B (b a))) := by
    refine congrArg F (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp
    · change update (fun _ => ContinuousLinearMap.id ℝ (ℝ × E)) i B j (update (Y K) i (b a) j) = _
      rw [update_of_ne hj,update_of_ne hj,update_of_ne hj]
      rfl
  have h3 (K : {j // j ≠ i} → Fin 4) : ∑ a, ‖F (update (Y K) i (B (b a)))‖ ^ 2 ≤
      c ^ 2 * ∑ a, ‖F (update (Y K) i (b a))‖ ^ 2 := by
    have h4 := functional_slot D hp hb (Complex.reCLM.comp (F.toContinuousLinearMap (Y K) i)) h
    have h5 := functional_slot D hp hb (Complex.imCLM.comp (F.toContinuousLinearMap (Y K) i)) h
    have h6 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
    simp only [h6,sum_add_distrib,mul_add]
    exact add_le_add h4 h5
  refine (sq_le_sq₀ (size_nonneg D _) (mul_nonneg hc (size_nonneg D _))).mp ?_
  rw [mul_pow,size_sq D hp hb,size_sq D hp hb,← (Equiv.funSplitAt i (Fin 4)).symm.sum_comp,
    ← (Equiv.funSplitAt i (Fin 4)).symm.sum_comp,Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right,mul_sum]
  refine sum_le_sum fun K _ => ?_
  simp only [h1,h2]
  exact h3 K

/-- The slot action of an endomorphism costs its operator norm in each slot. -/
theorem size_slots (F : (ℝ × E) [×r]→L[ℝ] ℂ) {B : (ℝ × E) →L[ℝ] (ℝ × E)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X, vsize D p (B X) ≤ c * vsize D p X) :
    size D p (slotSum B F) ≤ r * (c * size D p F) := by
  calc
    _ ≤ ∑ i : Fin r, size D p
        (F.compContinuousLinearMap (update (fun _ => .id ℝ (ℝ × E)) i B)) := size_sum D univ _
    _ ≤ ∑ _i : Fin r, c * size D p F := sum_le_sum fun i _ => size_slot D hp F hc h i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The observer length of a product of covectors. -/
theorem size_prodCov (α : Fin r → (ℝ × E) →L[ℝ] ℝ) :
    size D p (prodCov α) = ∏ i, size D p (one (α i)) := by
  have hb := observerBasis_ortho D hp
  set b := observerBasis D p
  refine (sq_eq_sq₀ (size_nonneg D _) (prod_nonneg fun i _ => size_nonneg D _)).mp ?_
  rw [size_sq D hp hb,← prod_pow,prod_congr rfl fun i _ => one_squares D hp hb (α i),
    prod_univ_sum,Fintype.piFinset_univ]
  refine sum_congr rfl fun I _ => ?_
  rw [prodCov_apply,Real.norm_eq_abs,sq_abs,prod_pow]

/-- A real tensor and its complexification have the same length. -/
theorem size_cx (T : (ℝ × E) [×r]→L[ℝ] ℝ) : size D p (cx T) = size D p T := by
  have hb := observerBasis_ortho D hp
  refine (sq_eq_sq₀ (size_nonneg D _) (size_nonneg D _)).mp ?_
  rw [size_sq D hp hb,size_sq D hp hb]
  exact sum_congr rfl fun I _ => by rw [cx_apply,Complex.norm_real]

end Slots

end Curvature.Optical.CapProducts
