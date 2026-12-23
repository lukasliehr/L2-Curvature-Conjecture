import Curvature.Optical.Buffer.MixedAngular

/-!
# Round covariant derivatives of products

The round covariant derivatives of a product are the sum over all distributions of the slots to the
two factors, as for every connection acting by derivations. So the square sums of a product in a
round orthonormal frame are bounded by the ones of the factors. This is used for the components of
`N = -b G^{1/2}p` in the exterior estimates of `st:fd147-3:exterior`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Aggregation.PrefixHeat

open Angular (Sphere Space)
open Exterior.RoundJets (angular angular_step angular_zero joint_smooth length length_le)
open Initial.CapArea (Frame)
open Initial.Cap.Outer (smooth_lift opened)
set_option synthInstance.maxSize 3072

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem off_origin {x : Space} (hx : x ≠ 0) : ({0}ᶜ : Set Space) ∈ 𝓝 x :=
  isClosed_singleton.isOpen_compl.mem_nhds hx

/-- The covariant jets of a smooth function are smooth off the origin. -/
theorem angular_jet_smooth {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) (k : ℕ) :
    ContDiffOn ℝ ∞ (angular f k) {0}ᶜ := by
  have h := joint_smooth (F := fun z : Space × Sphere => f z.2) opened
    (smooth_lift (hf.comp contMDiff_snd)) k
  exact h.comp ((contDiffOn_const (c := (0:Space))).prodMk contDiffOn_id) fun x hx => hx

theorem angular_jet_differentiable {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) (k : ℕ)
    {x : Space} (hx : x ≠ 0) : DifferentiableAt ℝ (angular f k) x :=
  ((angular_jet_smooth hf k).contDiffAt (off_origin hx)).differentiableAt (by simp)

/-- The covariant jets are additive. -/
theorem angular_jet_add {f g : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f)
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ g) (k : ℕ) : ∀ x ≠ 0,
      angular (fun ν => f ν + g ν) k x = angular f k x + angular g k x := by
  induction k with
  | zero =>
    intro x _
    ext v
    rfl
  | succ k ih =>
    intro x hx
    have he : angular (fun ν => f ν + g ν) k =ᶠ[𝓝 x] fun y => angular f k y + angular g k y :=
      Filter.mem_of_superset (off_origin hx) fun y hy => ih y hy
    ext v
    rw [add_apply,angular_step,angular_step,angular_step,he.fderiv_eq,
      fderiv_fun_add (angular_jet_differentiable hf k hx) (angular_jet_differentiable hg k hx),
      ih x hx]
    simp only [add_apply,Finset.sum_add_distrib]
    abel

/-- A distribution of `k` slots to two factors. -/
structure Split (k : ℕ) where
  j : ℕ
  l : ℕ
  a : Fin j → Fin k
  b : Fin l → Fin k
  bij : Function.Bijective (Sum.elim a b)

namespace Split

variable {k : ℕ} (s : Split k)

theorem card_eq : s.j + s.l = k := by
  have h := Fintype.card_of_bijective s.bij
  rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h

theorem left_injective : Function.Injective s.a := fun i i' h =>
  Sum.inl_injective (s.bij.1 (a₁ := .inl i) (a₂ := .inl i') h)

theorem right_injective : Function.Injective s.b := fun i i' h =>
  Sum.inr_injective (s.bij.1 (a₁ := .inr i) (a₂ := .inr i') h)

theorem disjoint (i : Fin s.j) (i' : Fin s.l) : s.a i ≠ s.b i' := fun h =>
  Sum.inl_ne_inr (s.bij.1 (a₁ := .inl i) (a₂ := .inr i') h)

/-- A new first slot for the first factor. -/
def left : Split (k+1) where
  j := s.j + 1
  l := s.l
  a := Fin.cons 0 (Fin.succ ∘ s.a)
  b := Fin.succ ∘ s.b
  bij := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro y
      refine Fin.cases ⟨.inl 0,rfl⟩ (fun y => ?_) y
      obtain ⟨z | z,hz⟩ := s.bij.2 y
      · exact ⟨.inl z.succ,congrArg Fin.succ hz⟩
      · exact ⟨.inr z,congrArg Fin.succ hz⟩
    · simp only [Fintype.card_sum,Fintype.card_fin]
      have := s.card_eq
      omega

/-- A new first slot for the second factor. -/
def right : Split (k+1) where
  j := s.j
  l := s.l + 1
  a := Fin.succ ∘ s.a
  b := Fin.cons 0 (Fin.succ ∘ s.b)
  bij := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro y
      refine Fin.cases ⟨.inr 0,rfl⟩ (fun y => ?_) y
      obtain ⟨z | z,hz⟩ := s.bij.2 y
      · exact ⟨.inl z,congrArg Fin.succ hz⟩
      · exact ⟨.inr z.succ,congrArg Fin.succ hz⟩
    · simp only [Fintype.card_sum,Fintype.card_fin]
      have := s.card_eq
      omega

omit [NormedSpace ℝ G] in
/-- A correction in one slot falls on the factor with this slot. -/
theorem sum_update (B : (Fin s.j → Space) → (Fin s.l → Space) → G) (u c : Fin k → Space) :
    ∑ i, B (Function.update u i (c i) ∘ s.a) (Function.update u i (c i) ∘ s.b) =
      ∑ i, B (Function.update (u ∘ s.a) i (c (s.a i))) (u ∘ s.b) +
        ∑ i, B (u ∘ s.a) (Function.update (u ∘ s.b) i (c (s.b i))) := by
  rw [← s.bij.sum_comp fun i =>
    B (Function.update u i (c i) ∘ s.a) (Function.update u i (c i) ∘ s.b),Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change B (Function.update u (s.a i) (c (s.a i)) ∘ s.a)
      (Function.update u (s.a i) (c (s.a i)) ∘ s.b) = _
    rw [Function.update_comp_eq_of_injective u s.left_injective,
      Function.update_comp_eq_of_notMem_range u]
    rintro ⟨i',h⟩
    exact s.disjoint i i' h.symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    change B (Function.update u (s.b i) (c (s.b i)) ∘ s.a)
      (Function.update u (s.b i) (c (s.b i)) ∘ s.b) = _
    rw [Function.update_comp_eq_of_injective u s.right_injective,
      Function.update_comp_eq_of_notMem_range u]
    rintro ⟨i',h⟩
    exact s.disjoint i' i h

end Split

private theorem jet_apply {k : ℕ} {A : Space → Exterior.RoundJets.Tensor E k} {x : Space}
    (hA : DifferentiableAt ℝ A x) (u : Fin k → Space) :
    HasFDerivAt (fun y => A y u)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space) E u).comp (fderiv ℝ A x)) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space) E u).hasFDerivAt.comp x
    hA.hasFDerivAt

/-- **The product rule.** There are `2^k` distributions of the slots, and the covariant jet of a
product is the sum of the products of the jets of the factors. -/
theorem angular_jet_product (Q : E →L[ℝ] F →L[ℝ] G) {f : Sphere → E} {g : Sphere → F}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ g) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Split k), Fintype.card ι = 2^k ∧
      ∀ x ≠ 0, ∀ v : Fin k → Space, angular (fun ν => Q (f ν) (g ν)) k x v =
        ∑ i, Q (angular f (s i).j x (v ∘ (s i).a)) (angular g (s i).l x (v ∘ (s i).b)) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => ⟨0,0,Fin.elim0,Fin.elim0,?_⟩,rfl,fun x _ v => ?_⟩
    · rw [Fintype.bijective_iff_surjective_and_card]
      exact ⟨fun y => y.elim0,rfl⟩
    · rw [Fintype.sum_unique]
      rfl
  | succ k ih =>
    obtain ⟨ι,_,s,hs,h⟩ := ih
    refine ⟨ι ⊕ ι,inferInstance,Sum.elim (fun i => (s i).left) fun i => (s i).right,?_,
      fun x hx v => ?_⟩
    · rw [Fintype.card_sum,hs]
      ring
    set u : Fin k → Space := Fin.tail v with hu
    have hd := angular_jet_differentiable (Q.isBoundedBilinearMap.contDiff.contMDiff.comp
      (hf.prodMk_space hg) : ContMDiff (𝓡 2) 𝓘(ℝ,G) ∞ fun ν => Q (f ν) (g ν)) k hx
    have he : (fun y => angular (fun ν => Q (f ν) (g ν)) k y u) =ᶠ[𝓝 x] fun y =>
        ∑ i, Q (angular f (s i).j y (u ∘ (s i).a)) (angular g (s i).l y (u ∘ (s i).b)) :=
      Filter.mem_of_superset (off_origin hx) fun y hy => h y hy u
    have h1 := (jet_apply hd u).unique ((HasFDerivAt.fun_sum fun i _ =>
      Q.hasFDerivAt_of_bilinear (jet_apply (angular_jet_differentiable hf (s i).j hx) _)
        (jet_apply (angular_jet_differentiable hg (s i).l hx) _)).congr_of_eventuallyEq he)
    have h2 := DFunLike.congr_fun h1 (v 0)
    rw [sum_apply] at h2
    replace h2 : fderiv ℝ (angular (fun ν => Q (f ν) (g ν)) k) x (v 0) u =
        ∑ i, (Q (angular f (s i).j x (u ∘ (s i).a))
            (fderiv ℝ (angular g (s i).l) x (v 0) (u ∘ (s i).b)) +
          Q (fderiv ℝ (angular f (s i).j) x (v 0) (u ∘ (s i).a))
            (angular g (s i).l x (u ∘ (s i).b))) := h2
    rw [angular_step]
    change fderiv ℝ (angular (fun ν => Q (f ν) (g ν)) k) x (v 0) u - ∑ i : Fin k, _ = _
    have h3 : ∑ m : Fin k, angular (fun ν => Q (f ν) (g ν)) k x
        (Function.update u m (⟪v 0,u m⟫ • x)) = ∑ i,
          (∑ m, Q (angular f (s i).j x (Function.update (u ∘ (s i).a) m
              (⟪v 0,u ((s i).a m)⟫ • x))) (angular g (s i).l x (u ∘ (s i).b)) +
            ∑ m, Q (angular f (s i).j x (u ∘ (s i).a)) (angular g (s i).l x
              (Function.update (u ∘ (s i).b) m (⟪v 0,u ((s i).b m)⟫ • x)))) := by
      rw [Finset.sum_congr rfl fun m _ => h x hx _,Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (s i).sum_update
        (fun a b => Q (angular f (s i).j x a) (angular g (s i).l x b)) u fun m => ⟪v 0,u m⟫ • x
    have hl (i : ι) : angular f (s i).left.j x (v ∘ (s i).left.a) =
        fderiv ℝ (angular f (s i).j) x (v 0) (u ∘ (s i).a) - ∑ m, angular f (s i).j x
          (Function.update (u ∘ (s i).a) m (⟪v 0,u ((s i).a m)⟫ • x)) :=
      angular_step f (s i).j x (v ∘ (s i).left.a)
    have hr (i : ι) : angular g (s i).right.l x (v ∘ (s i).right.b) =
        fderiv ℝ (angular g (s i).l) x (v 0) (u ∘ (s i).b) - ∑ m, angular g (s i).l x
          (Function.update (u ∘ (s i).b) m (⟪v 0,u ((s i).b m)⟫ • x)) :=
      angular_step g (s i).l x (v ∘ (s i).right.b)
    refine (congrArg₂ (· - ·) h2 h3).trans ?_
    rw [Fintype.sum_sum_type,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = Q (angular f (s i).left.j x (v ∘ (s i).left.a))
        (angular g (s i).l x (u ∘ (s i).b)) +
      Q (angular f (s i).j x (u ∘ (s i).a)) (angular g (s i).right.l x (v ∘ (s i).right.b))
    rw [hl,hr,map_sub,map_sub,sub_apply,map_sum,map_sum,sum_apply]
    abel

theorem apply_le_length {k : ℕ} {θ : Sphere} (b : Frame θ) (T : Exterior.RoundJets.Tensor E k)
    (I : Fin k → Fin 2) : ‖T fun i => (b (I i)).val‖ ≤ length b T :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun I : Fin k → Fin 2 => ‖T fun i => (b (I i)).val‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I))

theorem length_le_of_apply {k : ℕ} {θ : Sphere} (b : Frame θ)
    {T : Exterior.RoundJets.Tensor E k} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ I : Fin k → Fin 2, ‖T fun i => (b (I i)).val‖ ≤ M) : length b T ≤ 2^k * M := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun I _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h I) 2
  refine h1.trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,mul_pow,Nat.cast_pow,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- The square sums of a product over the slots of a round frame. -/
theorem product_length (Q : E →L[ℝ] F →L[ℝ] G) {f : Sphere → E} {g : Sphere → F}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ g) {θ : Sphere}
    (b : Frame θ) {k : ℕ} {M M' : ℝ} (h : ∀ j ≤ k, length b (angular f j θ.val) ≤ M)
    (h' : ∀ j ≤ k, length b (angular g j θ.val) ≤ M') :
    length b (angular (fun ν => Q (f ν) (g ν)) k θ.val) ≤ 4^k * (‖Q‖ * M * M') := by
  obtain ⟨ι,_,s,hs,he⟩ := angular_jet_product Q hf hg k
  have h0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (h 0 (Nat.zero_le k))
  have h0' : 0 ≤ M' := (Real.sqrt_nonneg _).trans (h' 0 (Nat.zero_le k))
  have hM : 0 ≤ ‖Q‖ * M * M' := by positivity
  refine (length_le_of_apply b (M := 2^k * (‖Q‖ * M * M')) (by positivity) fun I => ?_).trans_eq
    (by rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring)
  rw [he θ.val (ne_zero_of_mem_unit_sphere θ)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,hs,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]))
  have hc := (s i).card_eq
  refine (Q.le_opNorm₂ _ _).trans ?_
  gcongr
  · exact (apply_le_length b _ (I ∘ (s i).a)).trans (h _ (by omega))
  · exact (apply_le_length b _ (I ∘ (s i).b)).trans (h' _ (by omega))

theorem length_add_tensor_le {k : ℕ} {θ : Sphere} (b : Frame θ)
    (T T' : Exterior.RoundJets.Tensor E k) :
    length b (T + T') ≤ 2^k * (length b T + length b T') := by
  refine length_le_of_apply b (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun I => ?_
  exact (norm_add_le _ _).trans (add_le_add (apply_le_length b T I) (apply_le_length b T' I))

/-- The square sums of a sum of two functions. -/
theorem sum_length {f g : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f)
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ g) {θ : Sphere} (b : Frame θ) (k : ℕ) :
    length b (angular (fun ν => f ν + g ν) k θ.val) ≤
      2^k * (length b (angular f k θ.val) + length b (angular g k θ.val)) := by
  rw [angular_jet_add hf hg k θ.val (ne_zero_of_mem_unit_sphere θ)]
  exact length_add_tensor_le b _ _

/-- The jets of a fixed smooth function are bounded on the sphere. -/
theorem exists_jet_bound {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m, ∀ (θ : Sphere) (b : Frame θ), length b (angular f k θ.val) ≤ M := by
  have h (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Sphere, ‖angular f k θ.val‖ ≤ M := by
    have hc : Continuous fun θ : Sphere => ‖angular f k θ.val‖ :=
      ((angular_jet_smooth hf k).continuousOn.comp_continuous continuous_subtype_val fun θ =>
        ne_zero_of_mem_unit_sphere θ).norm
    obtain ⟨M,hM⟩ := (isCompact_range hc).bddAbove
    exact ⟨max M 0,le_max_right _ _,fun θ => (hM ⟨θ,rfl⟩).trans (le_max_left _ _)⟩
  choose M h0 hM using h
  have hn (k : ℕ) : 0 ≤ √((2:ℝ)^k) * M k := mul_nonneg (Real.sqrt_nonneg _) (h0 k)
  refine ⟨∑ k ∈ Finset.range (m+1), √((2:ℝ)^k) * M k,Finset.sum_nonneg fun k _ => hn k,
    fun k hk θ b => ?_⟩
  exact ((length_le b _).trans (mul_le_mul_of_nonneg_left (hM k θ) (Real.sqrt_nonneg _))).trans
    (Finset.single_le_sum (f := fun k => √((2:ℝ)^k) * M k) (fun k _ => hn k)
      (Finset.mem_range.mpr (by omega)))

end Curvature.Aggregation.PrefixHeat
