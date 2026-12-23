import Curvature.Measure.Coarea.SlabDivergence.Adjoint
import Curvature.ProductSlab.Atoms.NullForm
import Curvature.Strategy.Bootstrap.Potential

/-!
# The null form on a framed slab

Definition `st:improve2B:null-form` on every smooth framed slab. The scalars are complex functions
in `L¹_loc(dM)` whose weak spatial frame derivatives are in `L²_loc(dM)`. The compact sets of the
slab may meet both time faces. The derivatives are tested with the formal adjoints of the frame
fields and are unique almost everywhere, so the null form is one class in `L¹_loc(dM)`. Smooth
scalars belong to the class with their classical derivatives, by the divergence formula on the slab.
Hence the arrays (B9) and (B10) of the bootstrap assumptions are the arrays of the definition.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- The scalar `a` is in `L¹_loc(dM)` and has the weak spatial frame derivatives `x_i = e_ia` in
`L²_loc(dM)`. The local norms are taken on all compact subsets of the closed slab. -/
structure WeakGradient (a : S.M → ℂ) (x : Fin 3 → S.M → ℂ) : Prop where
  source : ∀ K, IsCompact K → MemLp a 1 (S.dM.restrict K)
  square : ∀ i K, IsCompact K → MemLp (x i) 2 (S.dM.restrict K)
  weak : ∀ i v, S.Test S.τ v →
    ∫ p, x i p * (v p : ℂ) ∂S.dM = ∫ p, a p * (S.adj i.succ v p : ℂ) ∂S.dM

theorem compact_lt_top {K : Set S.M} (hK : IsCompact K) : S.dM K < ⊤ :=
  (S.maximal.slab.dV_properties (EuclideanSpace.basisFun (Fin 4) ℝ)).2.1 K hK

theorem memLp_compact {F : S.M → ℂ} (hF : Continuous F) (q : ℝ≥0∞) {K : Set S.M}
    (hK : IsCompact K) : MemLp F q (S.dM.restrict K) := by
  haveI : IsFiniteMeasure (S.dM.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact S.compact_lt_top hK⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C (ae_restrict_of_forall_mem hK.measurableSet hC)

variable {S}

theorem locallyIntegrable_compact {F : S.M → ℂ}
    (hF : ∀ K, IsCompact K → MemLp F 1 (S.dM.restrict K)) : LocallyIntegrable F S.dM := by
  haveI : LocallyCompactSpace S.M := Manifold.locallyCompact_of_finiteDimensional A₄
  exact locallyIntegrable_iff.mpr fun K hK => memLp_one_iff_integrable.mp (hF K hK)

theorem Test.integrable_complex {F : S.M → ℂ} (hF : LocallyIntegrable F S.dM) {v : S.M → ℝ}
    (hv : S.Test S.τ v) : Integrable (fun p => F p * (v p : ℂ)) S.dM := by
  haveI : LocallyCompactSpace S.M := Manifold.locallyCompact_of_finiteDimensional A₄
  refine (hF.integrable_smul_left_of_hasCompactSupport hv.smooth.mdifferentiable.continuous
    hv.compact).congr (.of_forall fun p => ?_)
  change v p • F p = _
  rw [Complex.real_smul,mul_comm]

namespace WeakGradient

variable {a c : S.M → ℂ} {x y x' y' : Fin 3 → S.M → ℂ}

theorem locally_source (h : S.WeakGradient a x) : LocallyIntegrable a S.dM :=
  locallyIntegrable_compact h.source

theorem locally_derivative (h : S.WeakGradient a x) (i : Fin 3) : LocallyIntegrable (x i) S.dM :=
  locallyIntegrable_compact fun K hK => by
    haveI : IsFiniteMeasure (S.dM.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact S.compact_lt_top hK⟩
    exact (h.square i K hK).mono_exponent one_le_two

/-- The real and imaginary parts have the weak derivatives in the sense of real tests. -/
theorem represents (h : S.WeakGradient a x) (i : Fin 3) :
    S.Represents S.τ [i.succ] (fun p => (a p).re) (fun p => (x i p).re) ∧
      S.Represents S.τ [i.succ] (fun p => (a p).im) (fun p => (x i p).im) := by
  have hl {F : S.M → ℂ} (hF : LocallyIntegrable F S.dM) (L : ℂ →L[ℝ] ℝ) :
      LocallyIntegrableOn (fun p => L (F p)) (S.inner S.τ) S.dM := fun p _ => by
    obtain ⟨U,hU,hi⟩ := hF p
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,L.integrable_comp hi⟩
  have he (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, ∀ r : ℝ, L (z * r) = L z * r) {v : S.M → ℝ}
      (hv : S.Test S.τ v) : ∫ p, L (x i p) * v p ∂S.dM =
        ∫ p, L (a p) * S.adj i.succ v p ∂S.dM := by
    have h₁ := L.integral_comp_comm (hv.integrable_complex (h.locally_derivative i))
    have h₂ := L.integral_comp_comm ((hv.adj i.succ).integrable_complex h.locally_source)
    simp only [hL] at h₁ h₂
    rw [h₁,h₂,h.weak i v hv]
  exact ⟨⟨hl h.locally_source Complex.reCLM,hl (h.locally_derivative i) Complex.reCLM,
      fun v hv => he Complex.reCLM (fun z r => Complex.re_mul_ofReal z r) hv⟩,
    ⟨hl h.locally_source Complex.imCLM,hl (h.locally_derivative i) Complex.imCLM,
      fun v hv => he Complex.imCLM (fun z r => Complex.im_mul_ofReal z r) hv⟩⟩

/-- The weak derivatives are unique almost everywhere and depend only on the class of the scalar. -/
theorem unique (h : S.WeakGradient a x) (k : S.WeakGradient c y) (ha : a =ᵐ[S.dM] c) (i : Fin 3) :
    x i =ᵐ[S.dM] y i := by
  have h₁ := (h.represents i).1.ae_eq (k.represents i).1
    (ha.mono fun p hp => congrArg Complex.re hp)
  have h₂ := (h.represents i).2.ae_eq (k.represents i).2
    (ha.mono fun p hp => congrArg Complex.im hp)
  filter_upwards [h₁,h₂] with p h₁ h₂
  exact Complex.ext h₁ h₂

theorem congr (h : S.WeakGradient a x) (ha : a =ᵐ[S.dM] c) (hx : ∀ i, x i =ᵐ[S.dM] y i) :
    S.WeakGradient c y where
  source K hK := (h.source K hK).ae_eq (ae_restrict_of_ae ha)
  square i K hK := (h.square i K hK).ae_eq (ae_restrict_of_ae (hx i))
  weak i v hv := by
    refine (integral_congr_ae ?_).trans ((h.weak i v hv).trans (integral_congr_ae ?_))
    · filter_upwards [hx i] with p hp
      rw [hp]
    · filter_upwards [ha] with p hp
      rw [hp]

/-- For scalars of class `C¹` up to the time faces the weak derivatives are the classical ones. -/
theorem of_c1 {f : S.M → ℂ} (hf : Coarea.IsC1Map A₄ f) :
    S.WeakGradient f fun i p => mvfderiv A₄ f p (S.e i.succ p) := by
  have hY (i : Fin 3) : Coarea.IsC1Field A₄ (S.e i.succ) := (S.smooth i.succ).c1
  have h₁ (K) (hK : IsCompact K) := S.memLp_compact hf.continuous 1 hK
  have h₂ (i : Fin 3) (q : ℝ≥0∞) (K) (hK : IsCompact K) :=
    S.memLp_compact (hf.continuous_along (hY i)) q hK
  refine ⟨h₁,fun i => h₂ i 2,fun i v hv => ?_⟩
  let w : S.M → ℂ := fun p => (v p : ℂ)
  have hw : Coarea.IsC1Map A₄ w := hv.smooth.map.linear Complex.ofRealCLM
  have hs : tsupport w ⊆ tsupport v := closure_mono fun p hp hz => hp (by simp only [w,hz]; rfl)
  have hd (p : S.M) : mvfderiv A₄ w p (S.e i.succ p) =
      ((mvfderiv A₄ v p (S.e i.succ p) : ℝ) : ℂ) :=
    hv.smooth.map.linear_deriv Complex.ofRealCLM p _
  have hK : IsCompact (tsupport f ∩ tsupport w ∩ S.t ⁻¹' Icc S.zero.val S.last.val) :=
    hv.compact.of_isClosed_subset (((isClosed_tsupport f).inter (isClosed_tsupport w)).inter
      (isClosed_Icc.preimage S.maximal.clock_smooth.continuous)) fun p hp => hs hp.1.2
  obtain ⟨i₁,i₂,-,he⟩ := S.maximal.slab.volume_parts S.maximal.atlas (t₁ := S.zero) (t₂ := S.last)
    S.positive (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ) (hY i) hf hw
    hK
  have hz (r : S.J) (hr : (r:ℝ) ∉ Ioo 0 S.τ) (q : S.Leaf r) : w (S.j r q) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hq => hr ?_
    have hm : S.t (S.j r q) ∈ Ioo 0 S.τ := hv.support (hs hq)
    rwa [show S.t (S.j r q) = r from q.property] at hm
  have hcap (r : S.J) (hr : (r:ℝ) ∉ Ioo 0 S.τ) (G : S.Leaf r → ℂ) (ν : Measure (S.Leaf r)) :
      ∫ q, f (S.j r q) * w (S.j r q) * G q ∂ν = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℂ)) (.of_forall fun q => ?_)).trans
      (integral_zero _ _)
    exact (congrArg (fun z => f (S.j r q) * z * G q) (hz r hr q)).trans (by rw [mul_zero,zero_mul])
  have hu : S.t ⁻¹' Icc S.zero.val S.last.val = univ := S.cut_last
  rw [hcap S.last (fun h => lt_irrefl _ h.2),hcap S.zero (fun h => lt_irrefl _ h.1),sub_self,
    add_zero,hu,Measure.restrict_univ] at he
  rw [hu,integrableOn_univ] at i₁ i₂
  have j₁ := hv.integrable_complex (locallyIntegrable_compact (h₂ i 1))
  have j₂ := (hv.adj i.succ).integrable_complex (locallyIntegrable_compact h₁)
  refine sub_eq_zero.mp ((integral_sub j₁ j₂).symm.trans ?_)
  refine (integral_congr_ae (.of_forall fun p => ?_)).trans
    ((integral_add i₂ i₁).trans ((congrArg (_ + ·) he).trans (add_neg_cancel _)))
  have hv' : S.adj i.succ v p = -(mvfderiv A₄ v p (S.e i.succ p) +
      v p * Coarea.divergence S.metric.toSmoothMetric (S.e i.succ) p) :=
    congrArg Neg.neg (Coarea.divergence_smul S.metric.toSmoothMetric (hY i) hv.smooth.map p)
  change _ - f p * ((S.adj i.succ v p : ℝ) : ℂ) = w p * _ + f p * mvfderiv A₄ w p (S.e i.succ p)
  rw [hv',hd]
  push_cast
  ring

/-- Smooth real scalars, as complex scalars, with their classical frame derivatives. -/
theorem of_smooth {f : S.M → ℝ} (hf : SmoothScalar A₄ f) :
    S.WeakGradient (fun p => (f p : ℂ)) fun i p => ((S.d i.succ f p : ℝ) : ℂ) := by
  have h := of_c1 (S := S) (hf.map.linear Complex.ofRealCLM)
  exact h.congr EventuallyEq.rfl fun i => .of_forall fun p =>
    hf.map.linear_deriv Complex.ofRealCLM p _

/-- A real scalar has the real weak derivatives `y` in the sense of (N4) and of the class, if both
functions have the local integrability. -/
theorem ofReal_iff {b : S.M → ℝ} {z : Fin 3 → S.M → ℝ} :
    S.WeakGradient (fun p => (b p : ℂ)) (fun i p => (z i p : ℂ)) ↔
      (∀ K, IsCompact K → MemLp b 1 (S.dM.restrict K)) ∧
      (∀ i K, IsCompact K → MemLp (z i) 2 (S.dM.restrict K)) ∧
      ∀ i, S.Represents S.τ [i.succ] b (z i) := by
  constructor
  · intro h
    exact ⟨fun K hK => (h.source K hK).re,fun i K hK => (h.square i K hK).re,
      fun i => (h.represents i).1⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun K hK => (h₁ K hK).ofReal,fun i K hK => (h₂ i K hK).ofReal,fun i v hv => ?_⟩
    have h := (h₃ i).equation v hv
    have hc (F G : S.M → ℝ) : ∫ p, (F p : ℂ) * (G p : ℂ) ∂S.dM =
        ((∫ p, F p * G p ∂S.dM : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun p => (Complex.ofReal_mul _ _).symm)
    rw [hc,hc,h]
    rfl

end WeakGradient

variable {a c : S.M → ℂ} {x y : Fin 3 → S.M → ℂ}

/-- **Definition** `st:improve2B:null-form`. The null form `Q_ij(a,c) = e_ia e_jc - e_ja e_ic` is in
`L¹_loc(dM)`, bounded on every compact set by the norms of the derivatives in `L²`, and its class
depends only on the classes of the two scalars. -/
theorem null_form (h : S.WeakGradient a x) (k : S.WeakGradient c y) (i j : Fin 3) :
    (∀ K, IsCompact K → MemLp (ProductSlab.FixedPhase.nullForm x y i j) 1 (S.dM.restrict K) ∧
      eLpNorm (ProductSlab.FixedPhase.nullForm x y i j) 1 (S.dM.restrict K) ≤
        eLpNorm (x i) 2 (S.dM.restrict K) * eLpNorm (y j) 2 (S.dM.restrict K) +
          eLpNorm (x j) 2 (S.dM.restrict K) * eLpNorm (y i) 2 (S.dM.restrict K)) ∧
    LocallyIntegrable (ProductSlab.FixedPhase.nullForm x y i j) S.dM ∧
    ∀ a' c' x' y', a =ᵐ[S.dM] a' → c =ᵐ[S.dM] c' → S.WeakGradient a' x' → S.WeakGradient c' y' →
      ProductSlab.FixedPhase.nullForm x y i j =ᵐ[S.dM]
        ProductSlab.FixedPhase.nullForm x' y' i j := by
  have hb (K) (hK : IsCompact K) := ProductSlab.FixedPhase.nullForm_bound i j
    (fun l => h.square l K hK) fun l => k.square l K hK
  exact ⟨hb,locallyIntegrable_compact fun K hK => (hb K hK).1,fun _ _ _ _ ha hc h' k' =>
    ProductSlab.FixedPhase.nullForm_congr i j (h.unique h' ha) (k.unique k' hc)⟩

/-- For smooth real scalars the null form is the classical one. -/
theorem null_form_smooth {φ ψ : S.M → ℝ} (hφ : SmoothScalar A₄ φ) (hψ : SmoothScalar A₄ ψ)
    (h : S.WeakGradient (fun p => (φ p : ℂ)) x) (k : S.WeakGradient (fun p => (ψ p : ℂ)) y)
    (i j : Fin 3) :
    ProductSlab.FixedPhase.nullForm x y i j =ᵐ[S.dM] fun p => (S.nullForm i j φ ψ p : ℂ) := by
  refine ((null_form h k i j).2.2 _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl
    (WeakGradient.of_smooth hφ) (WeakGradient.of_smooth hψ)).trans (.of_forall fun p => ?_)
  simp only [ProductSlab.FixedPhase.nullForm,nullForm]
  push_cast
  rfl

variable (S)

theorem spatial_smooth (b : Fin 3 × Pair) : SmoothScalar A₄ (S.A b) := S.conn_smooth _ _ _

/-- The arrays (B9) and (B10) of `st:strategyoftheproof:bootstrap` are the arrays of the definition:
the entries of the spatial connection belong to the class with their classical derivatives, and the
entries of the arrays are `Q_ij((A_l)_{αβ},(A_k)_{γδ})` and `∑ₗ e_m((A_l)_{αβ}) e_l((A_k)_{γδ})`. -/
theorem null_arrays :
    (∀ b, S.WeakGradient (fun p => (S.A b p : ℂ)) fun i p => ((S.d i.succ (S.A b) p : ℝ) : ℂ)) ∧
    (∀ i j b b', S.nullA ((i,j),b,b') = S.nullForm i j (S.A b) (S.A b')) ∧
    (∀ i j b b' x y, S.WeakGradient (fun p => (S.A b p : ℂ)) x →
      S.WeakGradient (fun p => (S.A b' p : ℂ)) y →
      ProductSlab.FixedPhase.nullForm x y i j =ᵐ[S.dM] fun p => (S.nullA ((i,j),b,b') p : ℂ)) ∧
    (∀ m k r r', S.crossA ((m,k),r,r') = fun p => ∑ l : Fin 3,
      S.d m.succ (S.A (l,r)) p * S.d l.succ (S.A (k,r')) p) ∧
    (∀ m k r r' (x : Fin 3 → Fin 3 → S.M → ℂ) y,
      (∀ l, S.WeakGradient (fun p => (S.A (l,r) p : ℂ)) (x l)) →
      S.WeakGradient (fun p => (S.A (k,r') p : ℂ)) y →
      (fun p => ∑ l, x l m p * y l p) =ᵐ[S.dM] fun p => (S.crossA ((m,k),r,r') p : ℂ)) := by
  have hA (b) := WeakGradient.of_smooth (S.spatial_smooth b)
  refine ⟨hA,fun _ _ _ _ => rfl,fun i j b b' x y hx hy => null_form_smooth (S.spatial_smooth b)
    (S.spatial_smooth b') hx hy i j,fun _ _ _ _ => rfl,fun m k r r' x y hx hy => ?_⟩
  have h₁ := ae_all_iff.mpr fun l => (hx l).unique (hA (l,r)) EventuallyEq.rfl m
  have h₂ := ae_all_iff.mpr fun l => hy.unique (hA (k,r')) EventuallyEq.rfl l
  filter_upwards [h₁,h₂] with p h₁ h₂
  simp only [crossA,h₁,h₂]
  push_cast
  rfl

end Curvature.Strategy.Slab
