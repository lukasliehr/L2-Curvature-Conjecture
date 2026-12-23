import Curvature.Recovery.Generators
import Curvature.Recovery.Lists.Coefficients
import Curvature.Recovery.Lists.Operations
import Curvature.Recovery.WordLinear

/-!
# Moving a spatial letter to the front of a word

Lemma `st:fd178-1:spatial-order`. The spatial bracket has coefficients which are linear in the
spatial connection, and each further letter of the word acts by the product rule. By induction on
the word the difference `d_W d_i f - d_i d_W f` is a sum of at most `6 |W| 2^|W|` products
`± d_U A_j d_V f` with `|V| ≥ 1` and `|U| + |V| = |W|`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (D Setting)
open Connection.Family
open LapseWords (dW)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The products `(d_U A_j)^α_β d_V f` with `f ∈ S`, `|V| ≥ 1` and `|U| + |V| = n`. -/
def frontProducts (n : ℕ) (S : Set (M → ℝ)) : Set (M → ℝ) :=
  {F | ∃ U V : List (Fin 3), 1 ≤ V.length ∧ U.length + V.length = n ∧ ∃ (j : Fin 3) (α β : Fin 4),
    ∃ f ∈ S, F = fun p => dW C U (spatialEntry C α β j) p * dW C V f p}

/-- The spatial bracket on a smooth function. -/
theorem spatial_exchange (s u : Fin 3) {f : M → ℝ} (hf : SmoothScalar I f) (p : M) :
    C.d (fun q => C.d f q u) p s - C.d (fun q => C.d f q s) p u =
      ∑ j, spatialBracket C s u j p * C.d f p j := by
  have h : D I (Connection.bracket C.metric.toSmoothMetric (C.e s.succ) (C.e u.succ)) f p =
      Connection.operatorComm (D I (C.e s.succ)) (D I (C.e u.succ)) f p :=
    Connection.bracket_action C.metric.toSmoothMetric (C.smooth s.succ) (C.smooth u.succ) hf p
  rw [Connection.D,C.bracket_frame,Fin.sum_univ_succ,(C.spatial_structure s u p).1,zero_smul,
    zero_add,map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,(C.spatial_structure s u p).2,smul_eq_mul]
  rfl

variable {C} {S : Set (M → ℝ)} (hS : ∀ f ∈ S, SmoothScalar I f) {n N : ℕ} {F : M → ℝ}

theorem frontProducts_mono {S' : Set (M → ℝ)} (h : S ⊆ S') :
    frontProducts C n S ⊆ frontProducts C n S' := by
  rintro _ ⟨U,V,hV,hn,j,α,β,f,hf,rfl⟩
  exact ⟨U,V,hV,hn,j,α,β,f,h hf,rfl⟩

include hS

theorem frontProducts_smooth : ∀ F ∈ frontProducts C n S, SmoothScalar I F := by
  rintro _ ⟨U,V,-,-,j,α,β,f,hf,rfl⟩
  exact (dW_smooth C U (spatialEntry_smooth C α β j)).mul (dW_smooth C V (hS f hf))

/-- A further spatial derivative of a list doubles its length. -/
theorem front_derive (h : F ∈ lists (frontProducts C n S) N 1) (i : Fin 3) :
    (fun p => C.d F p i) ∈ lists (frontProducts C (n + 1) S) (2 * N) 1 := by
  have h' := Listed.bind (T := frontProducts C (n + 1) S) (K := 2) (β := 1)
    (φ := D I (C.e i.succ)) (fun _ c _ hu =>
      action_sum c fun k => frontProducts_smooth hS _ (hu k)) h zero_le_one ?_
  · rw [mul_comm 2 N,← one_mul (1:ℝ)]
    exact h'
  rintro _ ⟨U,V,hV,hn,j,α,β,f,hf,rfl⟩
  have he : D I (C.e i.succ) (fun p => dW C U (spatialEntry C α β j) p * dW C V f p) =
      (fun p => dW C (i :: U) (spatialEntry C α β j) p * dW C V f p) +
        fun p => dW C U (spatialEntry C α β j) p * dW C (i :: V) f p :=
    funext fun p => Connection.action_mul (dW_smooth C U (spatialEntry_smooth C α β j))
      (dW_smooth C V (hS f hf)) p
  have h₁ : (fun p => dW C (i :: U) (spatialEntry C α β j) p * dW C V f p) ∈
      frontProducts C (n + 1) S :=
    ⟨i :: U,V,hV,by simp only [List.length_cons]; omega,j,α,β,f,hf,rfl⟩
  have h₂ : (fun p => dW C U (spatialEntry C α β j) p * dW C (i :: V) f p) ∈
      frontProducts C (n + 1) S :=
    ⟨U,i :: V,by simp,by simp only [List.length_cons]; omega,j,α,β,f,hf,rfl⟩
  rw [he]
  exact (Listed.of_mem h₁).add (Listed.of_mem h₂)

/-- A word of spatial derivatives of a list. -/
theorem front_word (W : List (Fin 3)) (h : F ∈ lists (frontProducts C n S) N 1) :
    dW C W F ∈ lists (frontProducts C (n + W.length) S) (2 ^ W.length * N) 1 := by
  induction W with
  | nil => rwa [List.length_nil,pow_zero,one_mul]
  | cons i W ih =>
    refine lists_mono subset_rfl (le_of_eq ?_) le_rfl (front_derive hS ih i)
    rw [List.length_cons,pow_succ]
    ring

omit hS

/-- **Lemma** `st:fd178-1:spatial-order`. The difference `d_W d_i f - d_i d_W f` is a combination of
products `(d_U A_j)^α_β d_V f` with `|V| ≥ 1` and `|U| + 1 + |V| = |W| + 1`. The number of terms is
at most `6 |W| 2^|W|` and the coefficients have modulus at most one. -/
theorem front_letter (W : List (Fin 3)) (i : Fin 3) {f : M → ℝ} (hf : SmoothScalar I f) :
    (fun p => dW C W (fun q => C.d f q i) p - C.d (dW C W f) p i) ∈
      lists (frontProducts C W.length {f}) (6 * W.length * 2 ^ W.length) 1 := by
  have hS : ∀ u ∈ ({f} : Set (M → ℝ)), SmoothScalar I u := fun u hu => hu ▸ hf
  induction W with
  | nil =>
    have he : (fun p => dW C [] (fun q => C.d f q i) p - C.d (dW C [] f) p i) = 0 :=
      funext fun p => sub_self (C.d f p i)
    rw [he]
    exact lists_zero _ _ _
  | cons l W ih =>
    have hw := dW_smooth C W hf
    have hd := dW_smooth C W (hf.directional (C.smooth i.succ))
    -- the bracket of the first letter with the moving letter
    have h₁ : (fun p => ∑ j, spatialBracket C l i j p * C.d (dW C W f) p j) ∈
        lists (frontProducts C (W.length + 1) {f}) 6 1 := by
      have h (j : Fin 3) : (fun p => spatialBracket C l i j p * C.d (dW C W f) p j) ∈
          lists (frontProducts C (W.length + 1) {f}) 2 1 := by
        have h := lists_mul (spatialBracket_lists C l i j)
          (Listed.of_mem (mem_singleton fun p => C.d (dW C W f) p j))
        rw [mul_one,mul_one] at h
        refine lists_mono ?_ le_rfl le_rfl h
        rintro _ ⟨x,hx,y,rfl,rfl⟩
        rw [C.family_space] at hx
        obtain ⟨k,α,β,rfl⟩ := hx
        exact ⟨[],j :: W,by simp,by simp,k,α,β,f,rfl,rfl⟩
      have h' := Listed.sum_fin h
      have he : (fun p => ∑ j, spatialBracket C l i j p * C.d (dW C W f) p j) =
          ∑ j, fun p => spatialBracket C l i j p * C.d (dW C W f) p j :=
        funext fun p => (Finset.sum_apply p Finset.univ
          fun j p => spatialBracket C l i j p * C.d (dW C W f) p j).symm
      rw [he]
      exact h'
    have h₂ := Listed.add (front_derive hS ih l) h₁
    have he : (fun p => dW C (l :: W) (fun q => C.d f q i) p - C.d (dW C (l :: W) f) p i) =
        (fun p => C.d (fun q => dW C W (fun q => C.d f q i) q - C.d (dW C W f) q i) p l) +
          fun p => ∑ j, spatialBracket C l i j p * C.d (dW C W f) p j := by
      funext p
      rw [Pi.add_apply,← spatial_exchange C l i hw p]
      have h : C.d (fun q => dW C W (fun q => C.d f q i) q - C.d (dW C W f) q i) p l =
          C.d (dW C W fun q => C.d f q i) p l - C.d (fun q => C.d (dW C W f) q i) p l :=
        dW_sub C [l] hd (hw.directional (C.smooth i.succ)) p
      rw [h]
      change C.d (dW C W fun q => C.d f q i) p l - C.d (fun q => C.d (dW C W f) q l) p i = _
      ring
    rw [he]
    refine lists_mono subset_rfl ?_ le_rfl h₂
    rw [List.length_cons,pow_succ]
    have := Nat.one_le_two_pow (n := W.length)
    nlinarith

end Curvature.Recovery
