import Curvature.Coulomb.Data.Frames
import Curvature.DivCurl.Components.Norm

/-!
# The acceleration source

Lemma `st:fd042-1:acceleration-source`. In an orthonormal frame the lengths are norms of
arrays. The entries of `∇W` are `T_{αβ} - T_{βα}`, where `T` has the four product terms
from `∇a`, `∇k` and the two connection terms of the frame. Every product or contraction of
arrays is bounded by the product of the norms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X)
open Observer (OrthoFrame)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_product arrayNorm_contract arrayNorm_reindex
  arrayNorm_nonneg)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ} {g : BilinearField I M}

section Arrays

variable (hg : IsRiemannian I g) {p : M} {b : Basis (Fin 3) ℝ (TangentSpace I p)}
    (hb : OrthoFrame (g p).toBilinForm b)
include hb

theorem length_array (U : Field M V i) :
    length hg U p = √(∑ J : Fin i → Fin 3, ‖U p (b ∘ J)‖ ^ 2) := by
  rw [← Sequence.Bundle.length_sq hg hb]
  exact (Real.sqrt_sq (length_nonneg hg U p)).symm

theorem length_one (U : Field M V 1) :
    length hg U p = √(∑ j, ‖U p ![b j]‖ ^ 2) := by
  rw [length_array hg hb,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  congr 3
  exact funext fun l => by fin_cases l; rfl

theorem length_two (U : Field M V 2) :
    length hg U p = √(∑ j, ∑ l, ‖U p ![b j,b l]‖ ^ 2) := by
  rw [length_array hg hb,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  congr 3
  exact funext fun q => by fin_cases q <;> rfl

theorem length_three (U : Field M V 3) :
    length hg U p = √(∑ j, ∑ l, ∑ r, ‖U p ![b j,b l,b r]‖ ^ 2) := by
  rw [length_array hg hb,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  congr 3
  exact funext fun q => by fin_cases q <;> rfl

theorem array_one (U : Field M ℝ 1) : length hg U p = arrayNorm fun j => U p ![b j] := by
  simp only [length_one hg hb,arrayNorm,Real.norm_eq_abs,sq_abs]

theorem array_two (U : Field M ℝ 2) :
    length hg U p = arrayNorm fun x : Fin 3 × Fin 3 => U p ![b x.1,b x.2] := by
  simp only [length_two hg hb,arrayNorm,Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]

theorem array_three (U : Field M ℝ 3) :
    length hg U p = arrayNorm fun x : Fin 3 × Fin 3 × Fin 3 => U p ![b x.1,b x.2.1,b x.2.2] := by
  simp only [length_three hg hb,arrayNorm,Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]

omit hb in
theorem matrix_sq (A : Mat₃) : ‖A‖ ^ 2 = ∑ a, ∑ c, A a c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,frobenius_inner]
  simp only [sq]

theorem matrix_one (U : Field M Mat₃ 1) : length hg U p =
    arrayNorm fun x : Fin 3 × Fin 3 × Fin 3 => U p ![b x.1] x.2.1 x.2.2 := by
  simp only [length_one hg hb,arrayNorm,matrix_sq,Fintype.sum_prod_type]

theorem matrix_two (U : Field M Mat₃ 2) : length hg U p =
    arrayNorm fun x : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      U p ![b x.1,b x.2.1] x.2.2.1 x.2.2.2 := by
  simp only [length_two hg hb,arrayNorm,matrix_sq,Fintype.sum_prod_type]

end Arrays

/-- The one-form `W_{αβ}(Y) = g(a,E_α) k(Y,E_β) - g(a,E_β) k(Y,E_α)`. -/
def accelerationSource (g : BilinearField I M) (E : Fin 3 → TangentField X M)
    (a : TangentField X M) (k : Field M ℝ 2) : Field M Mat₃ 1 :=
  covector fun p =>
    { toFun := fun v => Matrix.of fun α β =>
        g p (a p) (E α p) * k p ![v,E β p] - g p (a p) (E β p) * k p ![v,E α p]
      map_add' := fun v w => by
        have h (e : TangentSpace I p) : k p ![v + w,e] = k p ![v,e] + k p ![w,e] :=
          (k p).cons_add ![e] v w
        ext α β
        simp only [h,Matrix.of_apply,Matrix.add_apply]
        ring
      map_smul' := fun c v => by
        have h (e : TangentSpace I p) : k p ![c • v,e] = c * k p ![v,e] :=
          (k p).cons_smul ![e] c v
        ext α β
        simp only [h,Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }

variable {E : Fin 3 → TangentField X M} {a : TangentField X M} {k : Field M ℝ 2}

omit [IsManifold I ∞ M] in
theorem accelerationSource_apply (p : M) (v : Fin 1 → TangentSpace I p) (α β : Fin 3) :
    accelerationSource g E a k p v α β =
      g p (a p) (E α p) * k p ![v 0,E β p] - g p (a p) (E β p) * k p ![v 0,E α p] := rfl

variable (hg : IsRiemannian I g) (h : Frame g E)

theorem two_smooth (hk : Smooth k) {W : Set M} (ho : IsOpen W) {Y Z : TangentField X M}
    (hY : SmoothOn Y W) (hZ : SmoothOn Z W) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun p => k p ![Y p,Z p]) W := by
  refine (hk.eval_smooth ho (Y := ![Y,Z]) fun j => ?_).congr fun p _ => ?_
  · fin_cases j
    exacts [hY,hZ]
  · exact congrArg (k p) (funext fun j => by fin_cases j <;> rfl)

include hg h in
theorem accelerationSource_smooth (ha : SmoothOn a univ) (hk : Smooth k) :
    Smooth (accelerationSource g E a k) :=
  covector_smooth_sum (fun q : Fin 3 × Fin 3 => Matrix.single q.1 q.2 (1:ℝ))
    (fun q p v => g p (a p) (E q.1 p) * k p ![v,E q.2 p] - g p (a p) (E q.2 p) * k p ![v,E q.1 p])
    (fun _ _ => matrix_sum _) fun q W ho Y hY => by
      have hE (j : Fin 3) : SmoothOn (E j) W := (h.smooth j).mono (subset_univ W)
      have hu (j : Fin 3) := pairing_smooth hg (ha.mono (subset_univ W)) (hE j)
      exact ((hu q.1).mul (two_smooth hk ho hY (hE q.2))).sub
        ((hu q.2).mul (two_smooth hk ho hY (hE q.1)))

/-- The entries of the covariant derivative of a matrix-valued one-form. -/
theorem cov_matrix {U : Field M Mat₃ 1} (hU : Smooth U) {Y : TangentField X M}
    (hY : SmoothOn Y univ) (p : M) (v : TangentSpace I p) (α β : Fin 3) :
    cov hg.toSmoothMetric U p ![v,Y p] α β =
      mvfderiv I (fun q => U q ![Y q] α β) p v -
        U p ![hg.toSmoothMetric.vectorDerivative Y p v] α β := by
  let L : Mat₃ →L[ℝ] ℝ := innerSL ℝ (Matrix.single α β (1:ℝ))
  have hL (A : Mat₃) : L A = A α β := by
    change ∑ i, ∑ j, Matrix.single α β (1:ℝ) i j * A i j = _
    simp [Matrix.single_apply,ite_and]
  have hc := hU.cov_along hg.toSmoothMetric isOpen_univ (mem_univ p) v (Y := fun _ => Y) fun _ => hY
  have hv : (Fin.cons v fun _ : Fin 1 => Y p : Fin 2 → TangentSpace I p) = ![v,Y p] :=
    funext fun j => by fin_cases j <;> rfl
  have hu : (update (fun _ : Fin 1 => Y p) 0 (hg.toSmoothMetric.vectorDerivative Y p v)) =
      ![hg.toSmoothMetric.vectorDerivative Y p v] := funext fun j => by fin_cases j; rfl
  rw [hv,Fin.sum_univ_one,hu] at hc
  have hs := (hU.eval_smooth isOpen_univ (Y := fun _ => Y) fun _ => hY).contMDiffAt
    (x := p) univ_mem
  let f : M → Mat₃ := Sequence.Bundle.eval U fun _ => Y
  have hd : mvfderiv I (L ∘ f) p v = L (mvfderiv I f p v) := by
    have h₁ := (L.hasFDerivAt.hasMFDerivAt).comp p (hs.mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun h₁.mfderiv v
  have he : L ∘ f = fun q => U q ![Y q] α β := by
    funext q
    refine (hL _).trans ?_
    refine congrArg (fun w => U q w α β) (funext fun j => ?_)
    fin_cases j
    rfl
  rw [he] at hd
  refine (hL _).symm.trans ?_
  rw [hc,map_sub,hd]
  exact congrArg (_ - ·) (hL _)

section Pure

abbrev Ix₂ := Fin 3 × Fin 3
abbrev Ix₃ := Fin 3 × Fin 3 × Fin 3
abbrev Ix₄ := Fin 3 × Fin 3 × Fin 3 × Fin 3

theorem arrayNorm_antisym {J : Type*} [Fintype J] (e : J ≃ J) (T : J → ℝ) :
    arrayNorm (fun x => T x - T (e x)) ≤ 2 * arrayNorm T := by
  have hn : arrayNorm (fun x => -T (e x)) = arrayNorm T := by
    rw [← arrayNorm_reindex e T]
    simp only [arrayNorm,neg_sq,comp_apply]
  refine (arrayNorm_add T fun x => -T (e x)).trans_eq ?_
  rw [hn,two_mul]

/-- The undifferentiated product. -/
theorem source_array (u : Fin 3 → ℝ) (κ : Ix₂ → ℝ) :
    arrayNorm (fun x : Ix₃ => u x.2.1 * κ (x.1,x.2.2) - u x.2.2 * κ (x.1,x.2.1)) ≤
      2 * arrayNorm u * arrayNorm κ := by
  let e : Ix₃ ≃ Fin 3 × Ix₂ := ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),
    fun _ => rfl,fun _ => rfl⟩
  let σ : Ix₃ ≃ Ix₃ := ⟨fun x => (x.1,x.2.2,x.2.1),fun x => (x.1,x.2.2,x.2.1),
    fun _ => rfl,fun _ => rfl⟩
  have hT : arrayNorm (fun x : Ix₃ => u x.2.1 * κ (x.1,x.2.2)) = arrayNorm u * arrayNorm κ :=
    (arrayNorm_reindex e fun x : Fin 3 × Ix₂ => u x.1 * κ x.2).trans (arrayNorm_product u κ)
  refine (arrayNorm_antisym σ fun x : Ix₃ => u x.2.1 * κ (x.1,x.2.2)).trans_eq ?_
  rw [hT,mul_assoc]

/-- The four terms of the differentiated product. -/
theorem derivative_array (u : Fin 3 → ℝ) (κ A : Ix₂ → ℝ) (N G : Ix₃ → ℝ) :
    let T : Ix₄ → ℝ := fun x =>
      (A (x.1,x.2.2.1) + ∑ d, u d * G (x.1,d,x.2.2.1)) * κ (x.2.1,x.2.2.2) +
        u x.2.2.1 * (N (x.1,x.2.1,x.2.2.2) + ∑ d, κ (x.2.1,d) * G (x.1,d,x.2.2.2))
    arrayNorm (fun x : Ix₄ => T x - T (x.1,x.2.1,x.2.2.2,x.2.2.1)) ≤
      2 * arrayNorm A * arrayNorm κ + 2 * arrayNorm u * arrayNorm N +
        4 * arrayNorm u * arrayNorm κ * arrayNorm G := by
  intro T
  let σ : Ix₄ ≃ Ix₄ := ⟨fun x => (x.1,x.2.1,x.2.2.2,x.2.2.1),fun x => (x.1,x.2.1,x.2.2.2,x.2.2.1),
    fun _ => rfl,fun _ => rfl⟩
  let B : Ix₂ → ℝ := fun x => ∑ d, u d * G (x.1,d,x.2)
  let C : Ix₃ → ℝ := fun x => ∑ d, κ (x.2.1,d) * G (x.1,d,x.2.2)
  have hB : arrayNorm B ≤ arrayNorm u * arrayNorm G := by
    let e : Ix₂ ≃ Unit × Ix₂ := ⟨fun x => ((),x),fun x => x.2,fun _ => rfl,fun _ => rfl⟩
    let e' : Unit × Fin 3 ≃ Fin 3 := ⟨fun x => x.2,fun x => ((),x),fun _ => rfl,fun _ => rfl⟩
    let e'' : Fin 3 × Ix₂ ≃ Ix₃ := ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
    have hh := arrayNorm_contract (u ∘ e') (G ∘ e'')
    rw [arrayNorm_reindex,arrayNorm_reindex] at hh
    exact (arrayNorm_reindex e _).trans_le hh
  have hC : arrayNorm C ≤ arrayNorm κ * arrayNorm G := by
    let e : Ix₃ ≃ Fin 3 × Ix₂ := ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
    have hh := arrayNorm_contract κ (G ∘ e.symm)
    rw [arrayNorm_reindex] at hh
    exact (arrayNorm_reindex e _).trans_le hh
  let P : Ix₄ → ℝ := fun x => (A + B) (x.1,x.2.2.1) * κ (x.2.1,x.2.2.2)
  let Q : Ix₄ → ℝ := fun x => u x.2.2.1 * (N + C) (x.1,x.2.1,x.2.2.2)
  have hP : arrayNorm P = arrayNorm (A + B) * arrayNorm κ := by
    let e : Ix₄ ≃ Ix₂ × Ix₂ := ⟨fun x => ((x.1,x.2.2.1),(x.2.1,x.2.2.2)),
      fun x => (x.1.1,x.2.1,x.1.2,x.2.2),fun _ => rfl,fun _ => rfl⟩
    exact (arrayNorm_reindex e fun x : Ix₂ × Ix₂ => (A + B) x.1 * κ x.2).trans
      (arrayNorm_product _ _)
  have hQ : arrayNorm Q = arrayNorm u * arrayNorm (N + C) := by
    let e : Ix₄ ≃ Fin 3 × Ix₃ := ⟨fun x => (x.2.2.1,x.1,x.2.1,x.2.2.2),
      fun x => (x.2.1,x.2.2.1,x.1,x.2.2.2),fun _ => rfl,fun _ => rfl⟩
    exact (arrayNorm_reindex e fun x : Fin 3 × Ix₃ => u x.1 * (N + C) x.2).trans
      (arrayNorm_product _ _)
  have h₁ : arrayNorm T ≤ arrayNorm P + arrayNorm Q := arrayNorm_add P Q
  have h₂ := mul_le_mul_of_nonneg_right ((arrayNorm_add A B).trans (add_le_add_right hB _))
    (arrayNorm_nonneg κ)
  have h₃ := mul_le_mul_of_nonneg_left ((arrayNorm_add N C).trans (add_le_add_right hC _))
    (arrayNorm_nonneg u)
  refine (arrayNorm_antisym σ T).trans ?_
  rw [hP,hQ] at h₁
  linarith

end Pure

include h in
/-- The pointwise bounds for `W` and `∇W`. -/
theorem acceleration_source (ha : SmoothOn a univ) (hk : Smooth k) (p : M) :
    length hg (accelerationSource g E a k) p ≤ 2 * vectorLength g a p * length hg k p ∧
    length hg (cov hg.toSmoothMetric (accelerationSource g E a k)) p ≤
      2 * derivativeLength hg a p * length hg k p +
        2 * vectorLength g a p * length hg (cov hg.toSmoothMetric k) p +
          4 * vectorLength g a p * length hg k p *
            length hg (rotational hg.toSmoothMetric E) p := by
  have hb := h.ortho p
  have hE (j : Fin 3) : h.basis p j = E j p := h.basis_apply p j
  let D := fun (Y : TangentField X M) (v : TangentSpace I p) =>
    hg.toSmoothMetric.vectorDerivative Y p v
  let u : Fin 3 → ℝ := fun α => g p (a p) (E α p)
  let κ : Ix₂ → ℝ := fun x => k p ![E x.1 p,E x.2 p]
  let A : Ix₂ → ℝ := fun x => g p (D a (E x.1 p)) (E x.2 p)
  let N : Ix₃ → ℝ := fun x => cov hg.toSmoothMetric k p ![E x.1 p,E x.2.1 p,E x.2.2 p]
  let G : Ix₃ → ℝ := fun x => g p (D (E x.2.2) (E x.1 p)) (E x.2.1 p)
  have hu : vectorLength g a p = arrayNorm u := by
    rw [← length_lower hg,array_one hg hb]
    simp only [hE]
    rfl
  have hκ : length hg k p = arrayNorm κ := by
    rw [array_two hg hb]
    simp only [hE]
    rfl
  have hA : derivativeLength hg a p = arrayNorm A := by
    rw [← length_cov_lower hg ha,array_two hg hb]
    simp only [hE,cov_lower hg ha]
    rfl
  have hN : length hg (cov hg.toSmoothMetric k) p = arrayNorm N := by
    rw [array_three hg hb]
    simp only [hE]
    rfl
  have hG : length hg (rotational hg.toSmoothMetric E) p = arrayNorm G := by
    rw [matrix_one hg hb]
    simp only [hE]
    rfl
  rw [hu,hκ,hA,hN,hG]
  constructor
  · refine le_trans (le_of_eq ?_) (source_array u κ)
    rw [matrix_one hg hb]
    simp only [hE]
    rfl
  · refine le_trans (le_of_eq ?_) (derivative_array u κ A N G)
    rw [matrix_two hg hb]
    refine congrArg arrayNorm (funext fun x => ?_)
    obtain ⟨c,l,α,β⟩ := x
    simp only [hE]
    have hEs (j : Fin 3) : SmoothOn (E j) univ := h.smooth j
    have hf (γ : Fin 3) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => g q (a q) (E γ q)) univ :=
      pairing_smooth hg ha (hEs γ)
    have hm (γ : Fin 3) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => k q ![E l q,E γ q]) univ :=
      two_smooth hk isOpen_univ (hEs l) (hEs γ)
    have hd {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f univ) :
        MDifferentiableAt I 𝓘(ℝ, ℝ) f p := (hf.contMDiffAt univ_mem).mdifferentiableAt (by simp)
    have hdu (γ : Fin 3) : mvfderiv I (fun q => g q (a q) (E γ q)) p (E c p) =
        A (c,γ) + ∑ d, u d * G (c,d,γ) := by
      have hc := hg.toSmoothMetric.cov_compatible (E c)
        ((ha.contMDiffAt univ_mem (x := p)).mdifferentiableAt (by simp))
        (((hEs γ).contMDiffAt univ_mem (x := p)).mdifferentiableAt (by simp))
      refine hc.trans (congrArg (A (c,γ) + ·) ?_)
      change g p (a p) (D (E γ) (E c p)) = _
      conv_lhs => rw [h.expand p (D (E γ) (E c p))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
    have hdm (γ : Fin 3) : mvfderiv I (fun q => k q ![E l q,E γ q]) p (E c p) =
        N (c,l,γ) + k p ![D (E l) (E c p),E γ p] + ∑ d, κ (l,d) * G (c,d,γ) := by
      have hc := hk.cov_along hg.toSmoothMetric isOpen_univ (mem_univ p) (E c p) (Y := ![E l,E γ])
        fun j => by fin_cases j <;> exact hEs _
      have h₀ : (Fin.cons (E c p) fun j : Fin 2 => (![E l,E γ] : Fin 2 → TangentField X M) j p :
          Fin 3 → TangentSpace I p) = ![E c p,E l p,E γ p] :=
        funext fun j => by fin_cases j <;> rfl
      have h₁ : (fun j : Fin 2 => (![E l,E γ] : Fin 2 → TangentField X M) j p) =
        ![E l p,E γ p] := funext fun j => by fin_cases j <;> rfl
      have h₂ : Sequence.Bundle.eval k ![E l,E γ] = fun q => k q ![E l q,E γ q] :=
        funext fun q => congrArg (k q) (funext fun j => by fin_cases j <;> rfl)
      have h₃ : update ![E l p,E γ p] 0 (D (E l) (E c p)) = ![D (E l) (E c p),E γ p] :=
        funext fun j => by fin_cases j <;> rfl
      have h₄ : update ![E l p,E γ p] 1 (D (E γ) (E c p)) = ![E l p,D (E γ) (E c p)] :=
        funext fun j => by fin_cases j <;> rfl
      rw [h₀,Fin.sum_univ_two,h₁,h₂] at hc
      change _ = _ - (k p (update ![E l p,E γ p] 0 (D (E l) (E c p))) +
        k p (update ![E l p,E γ p] 1 (D (E γ) (E c p)))) at hc
      rw [h₃,h₄] at hc
      have h₅ : k p ![E l p,D (E γ) (E c p)] = ∑ d, κ (l,d) * G (c,d,γ) := by
        rw [← h₄]
        conv_lhs => rw [h.expand p (D (E γ) (E c p))]
        rw [MultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MultilinearMap.map_update_smul,smul_eq_mul,mul_comm]
        refine congrArg₂ (· * ·) (congrArg (k p) (funext fun j => ?_)) rfl
        fin_cases j <;> rfl
      rw [← h₅]
      linarith
    have hW := cov_matrix hg (accelerationSource_smooth hg h ha hk) (hEs l) p (E c p) α β
    refine hW.trans ?_
    have hp : mvfderiv I (fun q => accelerationSource g E a k q ![E l q] α β) p (E c p) =
        (g p (a p) (E α p) * mvfderiv I (fun q => k q ![E l q,E β q]) p (E c p) +
          k p ![E l p,E β p] * mvfderiv I (fun q => g q (a q) (E α q)) p (E c p)) -
        (g p (a p) (E β p) * mvfderiv I (fun q => k q ![E l q,E α q]) p (E c p) +
          k p ![E l p,E α p] * mvfderiv I (fun q => g q (a q) (E β q)) p (E c p)) := by
      have h₁ := mvfderiv_sub ((hd (hf α)).mul (hd (hm β))) ((hd (hf β)).mul (hd (hm α)))
      rw [mvfderiv_mul (hd (hf α)) (hd (hm β)),mvfderiv_mul (hd (hf β)) (hd (hm α))] at h₁
      exact DFunLike.congr_fun h₁ (E c p)
    rw [hp,hdu,hdu,hdm,hdm,accelerationSource_apply]
    change (u α * (N (c,l,β) + k p ![D (E l) (E c p),E β p] + _) + κ (l,β) * _) -
      (u β * (N (c,l,α) + k p ![D (E l) (E c p),E α p] + _) + κ (l,α) * _) -
      (u α * k p ![D (E l) (E c p),E β p] - u β * k p ![D (E l) (E c p),E α p]) = _
    ring

end Curvature.Coulomb
