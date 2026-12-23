import Curvature.Connection.Buffer

/-!
# Smooth time families in the coordinate spaces

Lemma `st:fd042-1:bounded-slices`. A family of functions on `ℝ³` is a path in `C_b^r` or in
`Hʳ` if its members are represented by a path into that space. The partial derivatives of
positive order come from `D_x f` by the embedding `Hʳ⁺² → C_b^r`. The space `C_b^r` is a closed
subspace of the product of supremum spaces, and all time derivatives remain in it.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X degree)
open Connection
open Connection.Buffer (Cb H path_iff path_singleton)
open Sobolev (axis classicalGradient Gradient)
open Mixed (derivs unitIndex)

section Lift

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗᵢ[ℝ] G)

/-- Time derivatives of a curve in a closed subspace lie in the subspace. -/
theorem lift_jet {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {k : ℕ∞} {y : ℝ → F} {u : ℕ → ℝ → G}
    (h : Time.IsJet J k (L ∘ y) u) : ∃ v, Time.IsJet J k y v := by
  have hc : IsClosed (range L) := L.isometry.isClosedEmbedding.isClosed_range
  have hr (j : ℕ) (hj : (j : ℕ∞) ≤ k) : ∀ t ∈ J, u j t ∈ range L := by
    induction j with
    | zero => exact fun t ht => ⟨y t,(h.base ht).symm⟩
    | succ j ih =>
      intro t ht
      have hlt : (j : ℕ∞) < k := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp (h.derivative j hlt t ht)
      haveI : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp
        (uniqueDiffWithinAt_iff_accPt.mp (hJ t ht))
      refine hc.mem_of_tendsto hd (eventually_nhdsWithin_of_forall fun z hz => ?_)
      obtain ⟨a,ha⟩ := ih hlt.le z hz.1
      obtain ⟨b,hb⟩ := ih hlt.le t ht
      refine ⟨(z - t)⁻¹ • (a - b),?_⟩
      rw [map_smul,map_sub,ha,hb]
      rfl
  classical
  let v : ℕ → ℝ → F := fun j t => if hz : u j t ∈ range L then hz.choose else 0
  have hv (j : ℕ) (hj : (j : ℕ∞) ≤ k) (t : ℝ) (ht : t ∈ J) : L (v j t) = u j t := by
    have hz := hr j hj t ht
    change L (if hz : u j t ∈ range L then hz.choose else 0) = _
    rw [dif_pos hz]
    exact hz.choose_spec
  refine ⟨v,⟨fun t ht => ?_,fun j hj => ?_,fun j hj t ht => ?_⟩⟩
  · exact L.injective ((hv 0 zero_le t ht).trans (h.base ht))
  · rw [L.isometry.isEmbedding.continuousOn_iff]
    exact (h.continuous j hj).congr fun t ht => hv j hj t ht
  · have hj' : ((j+1 : ℕ) : ℕ∞) ≤ k := by exact_mod_cast Order.add_one_le_of_lt hj
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (h.derivative j hj t ht)
    rw [← hv (j+1) hj' t ht] at hd
    refine hasDerivWithinAt_iff_tendsto_slope.mpr
      (L.isometry.isEmbedding.tendsto_nhds_iff.mpr (hd.congr' ?_))
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    change (z - t)⁻¹ • (u j z - u j t) = L ((z - t)⁻¹ • (v j z - v j t))
    rw [map_smul,map_sub,hv j hj.le z hz.1,hv j hj.le t ht]

theorem lift_path {a b : ℝ} (hab : a ≤ b) {k : ℕ∞} {y : ℝ → F} (h : Buffer.Path a b k (L ∘ y)) :
    Buffer.Path a b k y := by
  rcases hab.eq_or_lt with rfl | hab
  · exact path_singleton _ _ _
  · obtain ⟨u,hu⟩ := (path_iff hab).mp h
    exact (path_iff hab).mpr (lift_jet L (uniqueDiffOn_Icc hab) hu)

end Lift

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {a b : ℝ} {k : ℕ∞} {r : ℕ}

/-- The functions `f t` on `ℝ³` form a path of class `Cᵏ` in `C_b^r`. -/
def BoundedPath [NormedSpace ℝ V] (a b : ℝ) (k : ℕ∞) (r : ℕ) (f : ℝ → X → V) : Prop :=
  ∃ F : ℝ → Cb r V, Buffer.Path a b k F ∧ ∀ t ∈ Icc a b, Cb.field (F t) = f t

/-- The functions `f t` on `ℝ³` represent a path of class `Cᵏ` in `Hʳ`. -/
def SobolevPath [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (a b : ℝ) (k : ℕ∞) (r : ℕ)
    (f : ℝ → X → V) : Prop :=
  ∃ F : ℝ → H r V, Buffer.Path a b k F ∧ ∀ t ∈ Icc a b, H.value r (F t) =ᵐ[volume] f t

/-- On a singleton the condition is membership of the single function. -/
theorem boundedPath_singleton [NormedSpace ℝ V] {f : ℝ → X → V} :
    BoundedPath a a k r f ↔ ContDiff ℝ r (f a) ∧
      ∀ α : JetIndex r, ∃ C, ∀ x, ‖derivs axis α.val (f a) x‖ ≤ C := by
  rw [← Cb.exists_iff]
  constructor
  · rintro ⟨F,-,h⟩
    exact ⟨F a,h a (left_mem_Icc.mpr le_rfl)⟩
  · rintro ⟨u,h⟩
    refine ⟨fun _ => u,path_singleton _ _ _,fun t ht => ?_⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact h

theorem sobolevPath_singleton [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {f : ℝ → X → V} :
    SobolevPath a a k r f ↔ ∃ u : H r V, H.value r u =ᵐ[volume] f a := by
  constructor
  · rintro ⟨F,-,h⟩
    exact ⟨F a,h a (left_mem_Icc.mpr le_rfl)⟩
  · rintro ⟨u,h⟩
    refine ⟨fun _ => u,path_singleton _ _ _,fun t ht => ?_⟩
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact h

/-- A constant family is a path over every interval. -/
theorem path_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) (a b : ℝ) :
    Buffer.Path a b k fun _ : ℝ => y := by
  by_cases hab : a = b
  · subst b
    exact path_singleton _ _ _
  · rw [Buffer.Path,if_neg hab]
    exact contDiffOn_const

theorem path_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y z : ℝ → Y}
    (hab : a ≤ b) (h : Buffer.Path a b k y) (he : ∀ t ∈ Icc a b, z t = y t) :
    Buffer.Path a b k z := by
  rcases hab.eq_or_lt with rfl | hab
  · exact path_singleton _ _ _
  · rw [Buffer.Path,if_neg hab.ne] at h ⊢
    exact h.congr he

/-- Bounded linear maps act on paths. -/
theorem path_linear {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {y : ℝ → Y} (h : Buffer.Path a b k y) (T : Y →L[ℝ] Z) :
    Buffer.Path a b k fun t => T (y t) :=
  Buffer.Path.comp h (H := T) T.contDiff.contDiffOn (U := univ) (mapsTo_univ _ _)

theorem path_prod {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {y : ℝ → Y} {z : ℝ → Z} (h : Buffer.Path a b k y) (h' : Buffer.Path a b k z) :
    Buffer.Path a b k fun t => (y t,z t) := by
  by_cases hab : a = b
  · subst b
    exact path_singleton _ _ _
  · rw [Buffer.Path,if_neg hab] at h h' ⊢
    exact h.prodMk h'

section Map

variable [NormedSpace ℝ V] [NormedSpace ℝ W]

theorem derivs_const (α : Weighted.Index) (c : V) :
    ∃ c' : V, derivs axis α (fun _ : X => c) = fun _ => c' := by
  induction α using Mixed.index_induction with
  | base => exact ⟨c,Mixed.derivs_zero _ _⟩
  | step α i ih =>
    obtain ⟨c',h⟩ := ih
    refine ⟨0,funext fun x => ?_⟩
    rw [Buffer.step (r := degree α + 1) contDiff_const (Nat.lt_succ_self _),h,fderiv_const_apply]
    rfl

/-- Pointwise application of a bounded linear map on `C_b^r`. -/
theorem exists_map (r : ℕ) (T : V →L[ℝ] W) : ∃ S : Cb r V →L[ℝ] Cb r W,
    ∀ u x, Cb.field (S u) x = T (Cb.field u x) := by
  obtain ⟨e,he⟩ := (Cb.exists_iff r fun _ : X => (1:ℝ)).mpr ⟨contDiff_const,fun α => by
    obtain ⟨c,hc⟩ := derivs_const α.val (1:ℝ)
    exact ⟨‖c‖,fun x => by rw [hc]⟩⟩
  let B : ℝ →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] W)
    (ContinuousLinearMap.id ℝ ℝ) T
  refine ⟨Cb.multiply r B e,fun u x => ?_⟩
  rw [Cb.multiply_apply,he]
  exact one_smul ℝ (T (Cb.field u x))

end Map

section Slices

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The partial derivatives of positive order as bounded functions of `D_x f`. -/
theorem exists_partial (r : ℕ) (β : JetIndex r) (i : Fin 3) :
    ∃ S : H (r+2) (Gradient 3 V) →L[ℝ] (X →ᵇ V), ∀ (u : H (r+2) (Gradient 3 V)) (f : X → V),
      ContDiff ℝ ∞ f → H.value (r+2) u =ᵐ[volume] classicalGradient f →
        ⇑(S u) = derivs axis (unitIndex i + β.val) f := by
  obtain ⟨T,hT⟩ := exists_map r (PiLp.proj 2 (fun _ : Fin 3 => V) i : Gradient 3 V →L[ℝ] V)
  refine ⟨(Cb.read β).comp (T.comp (H.embedding r)),fun u f hf he => ?_⟩
  have hc : Cb.field (H.embedding r u) = classicalGradient f :=
    (Continuous.ae_eq_iff_eq volume (Cb.regular _).continuous
      (Sobolev.classicalGradient_continuous (hf.of_le (by simp)))).mp
        ((H.embedding_ae u).trans he)
  have h₁ : Cb.field (T (H.embedding r u)) = derivs axis (unitIndex i) f := by
    funext x
    rw [hT,hc]
    have hs := Buffer.step (r := 1) (α := 0) (hf.of_le (by simp)) (by simp) i x
    rw [zero_add,Mixed.derivs_zero] at hs
    exact hs.symm
  change ⇑(Cb.read β (T (H.embedding r u))) = _
  rw [Cb.represents,h₁]
  exact Buffer.repeated (r := degree (unitIndex i) + degree β.val)
    (hf.of_le (mod_cast le_top)) le_rfl

/-- Bounds on `f` and all Sobolev orders of `D_x f` give all orders of bounded derivatives. -/
theorem bounded_slices {s b : ℝ} (hsb : s ≤ b) {f : ℝ → X → V}
    (hf : ∀ t ∈ Icc s b, ContDiff ℝ ∞ (f t)) (h₀ : BoundedPath s b ⊤ 0 f)
    (h : ∀ q, SobolevPath s b ⊤ q fun t => classicalGradient (f t)) (r : ℕ) :
    BoundedPath s b ⊤ r f := by
  obtain ⟨F₀,hF₀,he₀⟩ := h₀
  obtain ⟨D,hD,heD⟩ := h (r+2)
  let P := Cb 0 V × H (r+2) (Gradient 3 V)
  have hS (α : JetIndex r) : ∃ S : P →L[ℝ] (X →ᵇ V), ∀ t ∈ Icc s b,
      ⇑(S (F₀ t,D t)) = derivs axis α.val (f t) := by
    obtain ⟨α,hα⟩ := α
    induction α using Mixed.index_induction with
    | base =>
      refine ⟨(Cb.read (Buffer.zero 0)).comp (ContinuousLinearMap.fst ℝ _ _),fun t ht => ?_⟩
      change ⇑(Cb.read (Buffer.zero 0) (F₀ t)) = _
      rw [Cb.represents,he₀ t ht]
      rfl
    | step α i _ =>
      have hd : degree α ≤ r := by
        have h₁ := Weighted.mem_indices.mp hα
        rw [Weighted.degree_step] at h₁
        omega
      obtain ⟨S,hS⟩ := exists_partial (V := V) r ⟨α,Weighted.mem_indices.mpr hd⟩ i
      refine ⟨S.comp (ContinuousLinearMap.snd ℝ _ _),fun t ht => ?_⟩
      change ⇑(S (D t)) = derivs axis (α + unitIndex i) (f t)
      rw [hS (D t) (f t) (hf t ht) (heD t ht),add_comm]
  choose S hS using hS
  have hp : Buffer.Path s b ⊤ fun t => Buffer.join S (F₀ t,D t) :=
    path_linear (path_prod hF₀ hD) (Buffer.join S)
  have hm (t : ℝ) (ht : t ∈ Icc s b) : Buffer.join S (F₀ t,D t) ∈ Cb r V :=
    Cb.mem ((hf t ht).of_le (mod_cast le_top)) fun α => hS α t ht
  classical
  let F : ℝ → Cb r V := fun t => if ht : t ∈ Icc s b then ⟨_,hm t ht⟩ else 0
  have hF (t : ℝ) (ht : t ∈ Icc s b) : (F t).val = Buffer.join S (F₀ t,D t) := by
    change (if ht : t ∈ Icc s b then (⟨_,hm t ht⟩ : Cb r V) else 0).val = _
    rw [dif_pos ht]
  letI := FiniteDimensional.complete ℝ V
  refine ⟨F,lift_path (Cb r V).subtypeₗᵢ hsb (path_congr hsb hp hF),fun t ht => ?_⟩
  change ⇑((F t).val (Buffer.zero r)) = _
  rw [hF t ht]
  exact (hS (Buffer.zero r) t ht).trans (Mixed.derivs_zero _ _)

end Slices

end Curvature.Coulomb.Window
