import Curvature.DivCurl.Components.Norm
import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Optical.FixedFace.Projections.Splitting
import Curvature.Tensor.Bilinear

/-!
# One projection bound per slot

For `st:fd109-1:projection-derivatives`. Lengths of covariant tensors are square sums over
orthonormal frames and do not depend on the frame. In the frame `(1,0), (0,f₁), (0,f₂)` the error
of J maps a covector ρ to a covector with square sum at most `|w|²|ρ|²`. Summing over the other
arguments gives `|w||R|` per slot, and a block or a row keeps only some of the squares.
-/

open Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Projection

open Chart (Form)
open DivCurl (arrayNorm arrayNorm_eq arrayNorm_nonneg arrayNorm_sq)

variable {N E F : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- The square sum length of a covariant tensor over a triple of vectors. -/
def size (e : Fin 3 → F) (T : F [×r]→L[ℝ] ℝ) : ℝ :=
  arrayNorm fun I : Fin r → Fin 3 => T (e ∘ I)

/-- An orthonormal triple. -/
def Ortho (g : Form E) (e : Fin 3 → E) : Prop := ∀ i j, g (e i) (e j) = if i = j then 1 else 0

/-- An orthonormal pair of screen vectors. -/
structure ScreenPair (g : Form E) (V : E) (f : Fin 2 → E) : Prop where
  normal : ∀ i, g V (f i) = 0
  ortho : ∀ i j, g (f i) (f j) = if i = j then 1 else 0

/-- The orthonormal frame `(1,0), (0,f₁), (0,f₂)` of `ℝ ⊕ P`. -/
def lifted (f : Fin 2 → E) : Fin 3 → ℝ × E := Fin.cons (1,0) fun i => (0,f i)

omit [NormedSpace ℝ E] in
theorem lifted_zero (f : Fin 2 → E) : lifted f 0 = (1,0) := rfl

omit [NormedSpace ℝ E] in
theorem lifted_succ (f : Fin 2 → E) (i : Fin 2) : lifted f i.succ = (0,f i) := rfl

theorem join_lifted (V : E) (f : Fin 2 → E) (i : Fin 3) :
    join V (lifted f i) = (Fin.cons V f : Fin 3 → E) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [lifted_zero,join_apply,Fin.cons_zero,one_smul,add_zero]
  · rw [lifted_succ,join_apply,Fin.cons_succ,zero_smul,zero_add]

theorem size_nonneg (e : Fin 3 → F) (T : F [×r]→L[ℝ] ℝ) : 0 ≤ size e T := arrayNorm_nonneg _

theorem ScreenPair.triple {g : Form E} {V : E} {f : Fin 2 → E} (h : ScreenPair g V f)
    (hV : g V V = 1) (hs : ∀ v w, g v w = g w v) : Ortho g (Fin.cons V f) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa using hV
  · simpa [(Fin.succ_ne_zero j).symm] using h.normal j
  · simpa [Fin.succ_ne_zero i] using (hs _ _).trans (h.normal i)
  · simpa [Fin.succ_inj] using h.ortho i j

section Frames

variable {g : Form E} {e e' : Fin 3 → E}

theorem Ortho.exists_basis (h : Ortho g e) (hd : finrank ℝ E = 3) :
    ∃ b : Basis (Fin 3) ℝ E, ∀ i, b i = e i := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hd]; norm_num)
  have hl : LinearIndependent ℝ e := by
    refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
    have h' := congrArg (g (e i)) hc
    have hh (j : Fin 3) : g (e i) (e j) = if i = j then 1 else 0 := h i j
    simpa [hh,hi] using h'
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl (by simp [hd]),fun i => by simp⟩

/-- The expansion of a vector in an orthonormal triple. -/
theorem Ortho.expand (h : Ortho g e) (hd : finrank ℝ E = 3) (v : E) :
    v = ∑ i, g (e i) v • e i := by
  obtain ⟨b,hb⟩ := h.exists_basis hd
  have hc (i : Fin 3) : g (e i) v = b.repr v i := by
    conv_lhs => rw [← b.sum_repr v,map_sum]
    have hh (j : Fin 3) : g (e i) (e j) = if i = j then 1 else 0 := h i j
    simp [hb,hh]
  conv_lhs => rw [← b.sum_repr v]
  exact Finset.sum_congr rfl fun i _ => by rw [hc,hb]

theorem Ortho.square (h : Ortho g e) (hd : finrank ℝ E = 3) (hs : ∀ v w, g v w = g w v)
    (v : E) : g v v = ∑ i, g (e i) v ^ 2 := by
  conv_lhs => rw [h.expand hd v,map_sum]
  rw [← h.expand hd v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,hs v,sq]

theorem Ortho.nonneg (h : Ortho g e) (hd : finrank ℝ E = 3) (hs : ∀ v w, g v w = g w v)
    (v : E) : 0 ≤ g v v := by
  rw [h.square hd hs]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The length does not depend on the orthonormal frame. -/
theorem size_frames (h : Ortho g e) (h' : Ortho g e') (hd : finrank ℝ E = 3)
    (hs : ∀ v w, g v w = g w v) (T : E [×r]→L[ℝ] ℝ) : size e T = size e' T := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hd]; norm_num)
  have hi : Injective g.toBilinForm := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    rw [h.expand hd v]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : g (e i) v = 0 := (hs _ _).trans (DFunLike.congr_fun hv (e i))
    rw [this,zero_smul]
  let L : E ≃ₗ[ℝ] Dual ℝ E := g.toBilinForm.linearEquivOfInjective hi
    (Subspace.dual_finrank_eq).symm
  have key {e : Fin 3 → E} (h : Ortho g e) :
      size e T = Tensor.metricNorm L ((Tensor.covariantEquiv E r).symm T.toMultilinearMap) := by
    obtain ⟨b,hb⟩ := h.exists_basis hd
    have ho (i j : Fin 3) : L (b i) (b j) = if i = j then 1 else 0 := by
      rw [hb,hb]
      exact h i j
    rw [Tensor.metricNorm_ortho ho,EuclideanSpace.norm_eq,Fintype.sum_prod_type,
      Fintype.sum_unique,size,arrayNorm]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
    rw [Real.norm_eq_abs,sq_abs,PiLp.toLp_apply,Tensor.components_eq_evaluate,
      ← Tensor.covariant_apply,LinearEquiv.apply_symm_apply]
    exact congrArg (fun w => T w ^ 2) (funext fun i => (hb _).symm)
  rw [key h,key h']

end Frames

/-! ## One slot -/

/-- If an array of vectors has square sums at most `c²` times those of e, for every covector, then
replacing one slot costs a factor c. -/
theorem slot_bound (R : E [×r]→L[ℝ] ℝ) (e S : Fin 3 → E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ : E →L[ℝ] ℝ, ∑ j, ρ (S j) ^ 2 ≤ c ^ 2 * ∑ j, ρ (e j) ^ 2) (i : Fin r) :
    arrayNorm (fun I : Fin r → Fin 3 => R (update (e ∘ I) i (S (I i)))) ≤ c * size e R := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (size_nonneg _ _))
  rw [mul_pow,size,arrayNorm_sq,arrayNorm_sq,Finset.mul_sum]
  let σ := (Equiv.funSplitAt i (Fin 3)).symm
  rw [← σ.sum_comp,← σ.sum_comp,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun q _ => ?_
  let u : Fin r → E := e ∘ σ (0,q)
  have hi (k : Fin 3) : σ (k,q) i = k := by simp [σ,Equiv.funSplitAt,Equiv.piSplitAt]
  have hj (k : Fin 3) (j : Fin r) (hj : j ≠ i) : σ (k,q) j = q ⟨j,hj⟩ := by
    simp [σ,Equiv.funSplitAt,Equiv.piSplitAt,hj]
  have hu (k : Fin 3) (v : E) : update (e ∘ σ (k,q)) i v = update u i v := by
    funext j
    by_cases hji : j = i
    · subst hji
      rw [update_self,update_self]
    · rw [update_of_ne hji,update_of_ne hji]
      exact congrArg e ((hj k j hji).trans (hj 0 j hji).symm)
  have he (k : Fin 3) : e ∘ σ (k,q) = update u i (e k) := by
    rw [← hu k (e k)]
    conv_lhs => rw [← update_eq_self i (e ∘ σ (k,q))]
    rw [comp_apply,hi]
  have h' := h (R.toContinuousLinearMap u i)
  simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply] at h'
  simp only [hu,hi]
  simp only [he]
  rwa [← Finset.mul_sum]

/-- The error of J in one slot, on the frame `(1,0), (0,f₁), (0,f₂)`. -/
theorem slotError_bound {g : Form E} {V w : E} {f : Fin 2 → E} (hf : ScreenPair g V f)
    (hV : g V V = 1) (hs : ∀ v w, g v w = g w v) (hd : finrank ℝ E = 3) (hw : g V w = 0)
    (ρ : E →L[ℝ] ℝ) : ∑ j, ρ (slotError g V w (lifted f j)) ^ 2 ≤
      √(g w w) ^ 2 * ∑ j, ρ ((Fin.cons V f : Fin 3 → E) j) ^ 2 := by
  have ho := hf.triple hV hs
  have hq := ho.square hd hs w
  have hx := ho.expand hd w
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hw,zero_smul,zero_add,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,zero_pow two_ne_zero] at hq hx
  rw [Real.sq_sqrt (ho.nonneg hd hs w),hq]
  have h0 : slotError g V w (lifted f 0) = w := by
    rw [lifted_zero,slotError_apply,map_zero,zero_smul,sub_zero,one_smul]
  have h1 (i : Fin 2) : slotError g V w (lifted f i.succ) = -(g (f i) w) • V := by
    rw [lifted_succ,slotError_apply,zero_smul,zero_sub,neg_smul,hs]
  have hρ := congrArg ρ hx
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hρ
  simp only [Fin.sum_univ_succ,h0,h1,Fin.cons_zero,Fin.cons_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,map_smul,smul_eq_mul,hρ]
  nlinarith [sq_nonneg (g (f 0) w * ρ (f (Fin.succ 0)) - g (f (Fin.succ 0)) w * ρ (f 0))]

theorem arrayNorm_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (P : κ → ι → ℝ) :
    arrayNorm (fun a => ∑ i, P i a) ≤ ∑ i, arrayNorm (P i) := by
  simp only [arrayNorm_eq]
  have h : (WithLp.toLp 2 fun a => ∑ i, P i a : EuclideanSpace ℝ ι) =
      ∑ i, (WithLp.toLp 2 (P i) : EuclideanSpace ℝ ι) := by
    ext a
    simp
  rw [h]
  exact norm_sum_le _ _

variable {γ : Coefficients N E} {g : N → Form E} {V : N → E} {D : Set N} {x : N}

/-- The error of the derivative of `J^*R` is at most `r|w||R|`. -/
theorem Normal.size_error (H : Normal γ g V D x) (hd : finrank ℝ E = 3) {f : Fin 2 → E}
    (hf : ScreenPair (g x) (V x) f) {e : Fin 3 → E} (he : Ortho (g x) e)
    {R : N → E [×r]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x) (X : N) :
    size (lifted f) (sourceTen γ g V D (pull (fun y => join (V y)) R) x X -
      (ten γ D R x X).compContinuousLinearMap fun _ => join (V x)) ≤
        r * (√(g x (vec γ D V x X) (vec γ D V x X)) * size e (R x)) := by
  have hs := H.symm x H.mem
  have hV := H.unit x H.mem
  have ho := hf.triple hV hs
  rw [size_frames he ho hd hs (R x)]
  have hw (I : Fin r → Fin 3) (i : Fin r) : g x (V x) ((lifted f ∘ I) i).2 = 0 := by
    rw [comp_apply]
    refine Fin.cases ?_ (fun j => ?_) (I i)
    · exact map_zero _
    · exact hf.normal j
  have hp (I : Fin r → Fin 3) : (fun i => join (V x) ((lifted f ∘ I) i)) =
      (Fin.cons (V x) f : Fin 3 → E) ∘ I := funext fun i => join_lifted _ _ _
  have hE : (fun I : Fin r → Fin 3 => (sourceTen γ g V D (pull (fun y => join (V y)) R) x X -
      (ten γ D R x X).compContinuousLinearMap fun _ => join (V x)) (lifted f ∘ I)) =
      fun I => ∑ i, R x (update ((Fin.cons (V x) f : Fin 3 → E) ∘ I) i
        (slotError (g x) (V x) (vec γ D V x X) (lifted f (I i)))) := by
    funext I
    rw [sub_apply,H.pull_error hR X (hw I),hp,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,hp,add_sub_cancel_left]
    rfl
  rw [size,hE]
  refine (arrayNorm_sum _).trans ((Finset.sum_le_sum fun i _ => slot_bound (R x) _
    (fun j => slotError (g x) (V x) (vec γ D V x X) (lifted f j)) (Real.sqrt_nonneg _)
      (slotError_bound hf hV hs hd (H.vec_orth X)) i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-! ## Blocks and rows -/

theorem size_mono {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k : ℕ}
    {e : Fin 3 → F} {e' : Fin 3 → F'} {T : F [×r]→L[ℝ] ℝ} {T' : F' [×k]→L[ℝ] ℝ}
    (φ : (Fin r → Fin 3) → Fin k → Fin 3) (hφ : Injective φ)
    (h : ∀ I, T (e ∘ I) ^ 2 ≤ T' (e' ∘ φ I) ^ 2) : size e T ≤ size e' T' := by
  classical
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun I _ => h I).trans ?_)
  rw [← Finset.sum_image (f := fun J => T' (e' ∘ J) ^ 2) (s := Finset.univ) (g := φ)
    fun a _ b _ hab => hφ hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- Restriction to a block discards squares. -/
theorem size_part (f : Fin 2 → E) (T : (ℝ × E) [×r]→L[ℝ] ℝ) (c : Fin r → Part) :
    size (lifted f) (T.compContinuousLinearMap fun i => (c i).map) ≤ size (lifted f) T := by
  refine size_mono id injective_id fun I => ?_
  have hp (c : Part) (j : Fin 3) : c.map (lifted f j) = lifted f j ∨ c.map (lifted f j) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) j <;> cases c <;> simp [Part.map,lifted_zero,lifted_succ]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases h : ∀ i, (c i).map (lifted f (I i)) = lifted f (I i)
  · exact (congrArg (fun w => T w ^ 2) (funext h)).le
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [T.map_coord_zero i ((hp (c i) (I i)).resolve_left hi),zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The row with first argument `(1,0)` discards squares. -/
theorem size_row (f : Fin 2 → E) (T : (ℝ × E) [×r+1]→L[ℝ] ℝ) :
    size (lifted f) (T.curryLeft (1,0)) ≤ size (lifted f) T := by
  refine size_mono (fun I => Fin.cons 0 I)
    (Fin.cons_right_injective (α := fun _ : Fin (r+1) => Fin 3) 0) fun I => ?_
  rw [ContinuousMultilinearMap.curryLeft_apply]
  refine (congrArg (fun w => T w ^ 2) (funext fun i => ?_)).le
  exact Fin.cases rfl (fun _ => rfl) i

theorem size_screen (f : Fin 2 → E) (T : (ℝ × E) [×r]→L[ℝ] ℝ) :
    √(∑ w : Fin r → Fin 2, T (fun i => (0,f (w i))) ^ 2) ≤ size (lifted f) T := by
  classical
  refine Real.sqrt_le_sqrt ?_
  have hi : Injective fun (w : Fin r → Fin 2) (i : Fin r) => (w i).succ := fun a b h =>
    funext fun i => Fin.succ_injective _ (congrFun h i)
  refine (Finset.sum_image (f := fun J : Fin r → Fin 3 => T (lifted f ∘ J) ^ 2)
    (s := Finset.univ) (g := fun (w : Fin r → Fin 2) i => (w i).succ)
      fun a _ b _ hab => hi hab).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

section Main

variable (H : Normal γ g V D x) (hd : finrank ℝ E = 3) {f : Fin 2 → E}
    (hf : ScreenPair (g x) (V x) f) {e : Fin 3 → E} (he : Ortho (g x) e)
include H hd hf he

/-- The same bound on any block. -/
theorem Normal.part_error {R : N → E [×r]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x)
    (c : Fin r → Part) (X : N) :
    size (lifted f) (sourceTen γ g V D (fun y => (pull (fun y => join (V y)) R
        y).compContinuousLinearMap fun i => (c i).map) x X -
      ((ten γ D R x X).compContinuousLinearMap fun _ => join (V x)).compContinuousLinearMap
        fun i => (c i).map) ≤ r * (√(g x (vec γ D V x X) (vec γ D V x X)) * size e (R x)) := by
  rw [H.source_part (pull_diff hR H.join_diff)]
  exact (size_part f _ c).trans (H.size_error hd hf he hR X)

/-- The same bound on the row with first argument `(1,0)`. -/
theorem Normal.row_error {R : N → E [×r+1]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x)
    (X : N) : size (lifted f) (sourceTen γ g V D (fun y => (pull (fun y => join (V y)) R
        y).curryLeft (1,0)) x X -
      ((ten γ D R x X).compContinuousLinearMap fun _ => join (V x)).curryLeft (1,0)) ≤
        (r+1 : ℕ) * (√(g x (vec γ D V x X) (vec γ D V x X)) * size e (R x)) := by
  rw [H.source_row (pull_diff hR H.join_diff)]
  exact (size_row f _).trans (H.size_error hd hf he hR X)

end Main

end Curvature.Optical.FixedFace.Projection
