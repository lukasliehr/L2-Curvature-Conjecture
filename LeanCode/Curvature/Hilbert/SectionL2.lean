import Curvature.Hilbert.Sections.Basic
import Curvature.Hilbert.Pairings
import Curvature.Hilbert.Conventions
import Mathlib.Analysis.Normed.Module.TransferInstance

/-!
# Square-integrable sections in a measurable orthonormal frame

Definition 6.9 (`st:fd006-1:bundle-data`) and Lemma 6.10
(`st:fd006-1:measurable-frame`). The quotient uses equality in each
actual fibre. A measurable frame identifies it with Euclidean L²,
including rank zero. The given σ-algebra on the base need only contain
the Borel sets. The measure need not be complete.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.Sections

variable {M F : Type*} {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [MeasurableSpace M] {μ : Measure M}
    {s t : ∀ x, V x}

/-- Membership refers to a measurable section and the scalar L² norm
of its length. -/
def MemL2 (F : Type*) [TopologicalSpace (TotalSpace F V)] (μ : Measure M)
    (s : ∀ x, V x) : Prop :=
  MeasurableSection F s ∧ MemLp (fun x => ‖s x‖) 2 μ

theorem MemL2.congr (hs : MemL2 F μ s) (ht : MeasurableSection F t)
    (he : ∀ᵐ x ∂μ, s x = t x) : MemL2 F μ t :=
  ⟨ht,hs.2.ae_eq (he.mono fun _ hx => congrArg norm hx)⟩

/-- A measurable representative may be changed on a null set as long
as the replacement is still measurable for the given σ-algebra. -/
def aeSetoid (F : Type*) (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] (μ : Measure M) : Setoid {s : ∀ x, V x // MemL2 F μ s} where
  r u v := ∀ᵐ x ∂μ, u.val x = v.val x
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,fun h => h.mono fun _ hx => hx.symm,
    fun h k => (h.and k).mono fun _ hx => hx.1.trans hx.2⟩

variable [TopologicalSpace M] [∀ x, InnerProductSpace ℝ (V x)] {m : ℕ}

/-- The frame indicates the chosen realization of the Hilbert structure.
The setoid is independent of that choice. -/
structure L2 (U : Frame F V m) (μ : Measure M) where
  val : Quotient (aeSetoid F V μ)

namespace Frame

variable (U : Frame F V m)

def classOf (hs : MemL2 F μ s) : L2 U μ := ⟨Quotient.mk _ ⟨s,hs⟩⟩

theorem classOf_eq_iff (hs : MemL2 F μ s) (ht : MemL2 F μ t) :
    U.classOf hs = U.classOf ht ↔ ∀ᵐ x ∂μ, s x = t x :=
  ⟨fun he => Quotient.exact (congrArg L2.val he),fun he => congrArg L2.mk (Quotient.sound he)⟩

theorem exists_classOf (q : L2 U μ) : ∃ s : ∀ x, V x, ∃ hs : MemL2 F μ s, U.classOf hs = q := by
  obtain ⟨q⟩ := q
  exact Quotient.inductionOn q fun v => ⟨v.val,v.property,rfl⟩

omit [MeasurableSpace M] in
theorem norm_toCoords (s : ∀ x, V x) (x : M) : ‖U.toCoords s x‖ = ‖s x‖ :=
  (U.iso x).norm_map _

theorem size_toCoords (μ : Measure M) (s : ∀ x, V x) :
    eLpNorm (U.toCoords s) 2 μ = eLpNorm (fun x => ‖s x‖) 2 μ := by
  rw [← eLpNorm_norm]
  simp only [U.norm_toCoords]

theorem mem_toCoords (hs : MemL2 F μ s) : MemLp (U.toCoords s) 2 μ :=
  ⟨(U.measurable_toCoords hs.1).aestronglyMeasurable,(U.size_toCoords μ s).trans_lt hs.2.2⟩

theorem toCoords_ae_iff : U.toCoords s =ᵐ[μ] U.toCoords t ↔ ∀ᵐ x ∂μ, s x = t x :=
  ⟨fun h => h.mono fun x hx => (U.iso x).injective hx,
    fun h => h.mono fun x hx => congrArg (U.iso x) hx⟩

private def coordinateClass (μ : Measure M) (q : L2 U μ) : Lp (Model m) 2 μ :=
  Quotient.lift (fun v => (U.mem_toCoords v.property).toLp (U.toCoords v.val))
    (fun s t h => ((U.mem_toCoords s.property).toLp_eq_toLp_iff
      (U.mem_toCoords t.property)).mpr (U.toCoords_ae_iff.mpr h)) q.val

variable [OpensMeasurableSpace M]

theorem mem_iff (s : ∀ x, V x) :
    MemL2 F μ s ↔ Measurable (U.toCoords s) ∧ MemLp (U.toCoords s) 2 μ :=
  ⟨fun hs => ⟨U.measurable_toCoords hs.1,U.mem_toCoords hs⟩,fun h =>
    ⟨(U.measurable_iff _).mpr h.1,by simpa only [U.norm_toCoords] using h.2.norm⟩⟩

include U in
theorem mem_iff_square (hs : MeasurableSection F s) :
    MemL2 F μ s ↔ (∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂μ) < ⊤ := by
  rw [U.mem_iff,and_iff_right (U.measurable_toCoords hs),
    measurable_finite (U.measurable_toCoords hs),
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  simp only [← ofReal_norm,U.norm_toCoords,ENNReal.toReal_ofNat,ENNReal.rpow_two,
    ENNReal.ofReal_pow (norm_nonneg _)]

theorem mem_fromCoords {f : M → Model m} (hf : Measurable f) (hm : MemLp f 2 μ) :
    MemL2 F μ (U.fromCoords f) := by
  rw [U.mem_iff,U.toCoords_fromCoords]
  exact ⟨hf,hm⟩

include U in
theorem mem_zero (μ : Measure M) : MemL2 F μ (0 : ∀ x, V x) := by
  rw [U.mem_iff,show U.toCoords 0 = 0 from funext fun _ => map_zero _]
  exact ⟨measurable_const,MemLp.zero⟩

include U in
theorem mem_sub (hs : MemL2 F μ s) (ht : MemL2 F μ t) : MemL2 F μ (s-t) := by
  rw [U.mem_iff,show U.toCoords (s-t) = U.toCoords s - U.toCoords t from
    funext fun _ => map_sub _ _ _]
  exact ⟨(U.measurable_toCoords hs.1).sub (U.measurable_toCoords ht.1),
    (U.mem_toCoords hs).sub (U.mem_toCoords ht)⟩

include U in
theorem mem_add (hs : MemL2 F μ s) (ht : MemL2 F μ t) : MemL2 F μ (s+t) := by
  rw [U.mem_iff,show U.toCoords (s+t) = U.toCoords s + U.toCoords t from
    funext fun _ => map_add _ _ _]
  exact ⟨(U.measurable_toCoords hs.1).add (U.measurable_toCoords ht.1),
    (U.mem_toCoords hs).add (U.mem_toCoords ht)⟩

include U in
theorem mem_smul (c : ℝ) (hs : MemL2 F μ s) : MemL2 F μ (c • s) := by
  rw [U.mem_iff,show U.toCoords (c • s) = c • U.toCoords s from
    funext fun _ => map_smul _ _ _]
  exact ⟨(U.measurable_toCoords hs.1).const_smul c,(U.mem_toCoords hs).const_smul c⟩

private def fromLp (μ : Measure M) (u : Lp (Model m) 2 μ) : L2 U μ :=
  U.classOf (U.mem_fromCoords (Lp.stronglyMeasurable u).measurable (Lp.memLp u))

private def equiv (μ : Measure M) : L2 U μ ≃ Lp (Model m) 2 μ where
  toFun := U.coordinateClass μ
  invFun := U.fromLp μ
  left_inv q := by
    obtain ⟨s,hs,rfl⟩ := U.exists_classOf q
    apply (U.classOf_eq_iff _ _).mpr
    apply U.toCoords_ae_iff.mp
    rw [U.toCoords_fromCoords]
    exact (U.mem_toCoords hs).coeFn_toLp
  right_inv u := by
    apply Lp.ext
    have hh := (U.mem_toCoords (U.mem_fromCoords (Lp.stronglyMeasurable u).measurable
      (Lp.memLp u))).coeFn_toLp
    exact hh.trans (EventuallyEq.of_eq (U.toCoords_fromCoords _))

end Frame

variable [OpensMeasurableSpace M] {U : Frame F V m}

instance : NormedAddCommGroup (L2 U μ) :=
  letI := (U.equiv μ).addCommGroup
  NormedAddCommGroup.induced _ _ (U.equiv μ).addEquiv (U.equiv μ).injective

instance : InnerProductSpace ℝ (L2 U μ) :=
  letI := (U.equiv μ).module ℝ
  InnerProductSpace.induced ((U.equiv μ).linearEquiv ℝ)

/-- The map of section classes in any measurable orthonormal frame. -/
def Frame.sectionIso (U : Frame F V m) (μ : Measure M) :
    L2 U μ ≃ₗᵢ[ℝ] Lp (Model m) 2 μ where
  toLinearEquiv := (U.equiv μ).linearEquiv ℝ
  norm_map' _ := rfl

instance : CompleteSpace (L2 U μ) := (U.sectionIso μ).toIsometryEquiv.completeSpace

namespace Frame

variable (U : Frame F V m)

theorem sectionIso_classOf (hs : MemL2 F μ s) :
    U.sectionIso μ (U.classOf hs) = (U.mem_toCoords hs).toLp (U.toCoords s) := rfl

theorem sectionIso_ae (hs : MemL2 F μ s) :
    ⇑(U.sectionIso μ (U.classOf hs)) =ᵐ[μ] U.toCoords s :=
  (U.mem_toCoords hs).coeFn_toLp

/-- Addition in the transported Hilbert space is pointwise addition
of representatives. -/
theorem classOf_add (hs : MemL2 F μ s) (ht : MemL2 F μ t) :
    U.classOf (U.mem_add hs ht) = U.classOf hs + U.classOf ht := by
  apply (U.sectionIso μ).injective
  rw [map_add,sectionIso_classOf,sectionIso_classOf,sectionIso_classOf,← MemLp.toLp_add]
  apply (MemLp.toLp_eq_toLp_iff _ _).mpr
  exact .of_forall fun _ => map_add _ _ _

@[simp] theorem classOf_zero (μ : Measure M) : U.classOf (U.mem_zero μ) = 0 := by
  have he := U.classOf_add (U.mem_zero μ) (U.mem_zero μ)
  rw [show U.classOf (U.mem_add (U.mem_zero μ) (U.mem_zero μ)) = U.classOf (U.mem_zero μ)
      from (U.classOf_eq_iff _ _).mpr (.of_forall fun _ => add_zero _)] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem classOf_sub (hs : MemL2 F μ s) (ht : MemL2 F μ t) :
    U.classOf (U.mem_sub hs ht) = U.classOf hs - U.classOf ht := by
  apply (U.sectionIso μ).injective
  rw [map_sub,sectionIso_classOf,sectionIso_classOf,sectionIso_classOf,← MemLp.toLp_sub]
  apply (MemLp.toLp_eq_toLp_iff _ _).mpr
  exact .of_forall fun _ => map_sub _ _ _

theorem classOf_smul (c : ℝ) (hs : MemL2 F μ s) :
    U.classOf (U.mem_smul c hs) = c • U.classOf hs := by
  apply (U.sectionIso μ).injective
  rw [map_smul,sectionIso_classOf,sectionIso_classOf,← MemLp.toLp_const_smul]
  apply (MemLp.toLp_eq_toLp_iff _ _).mpr
  exact .of_forall fun _ => map_smul _ _ _

theorem classOf_norm (hs : MemL2 F μ s) :
    ‖U.classOf hs‖ = (eLpNorm (fun x => ‖s x‖) 2 μ).toReal := by
  rw [← (U.sectionIso μ).norm_map,sectionIso_classOf,Lp.norm_toLp,U.size_toCoords]

theorem classOf_integral (hs : MemL2 F μ s) :
    ‖U.classOf hs‖ = ((∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ)).toReal := by
  rw [← (U.sectionIso μ).norm_map,sectionIso_classOf,Lp.norm_toLp,
    finite_norm_formula _ (by norm_num) (by simp)]
  simp only [U.norm_toCoords,ENNReal.toReal_ofNat,Real.rpow_two]

theorem classOf_pairing (hs : MemL2 F μ s) (ht : MemL2 F μ t) :
    Integrable (fun x => ⟪s x,t x⟫) μ ∧
    ⟪U.classOf hs,U.classOf ht⟫ = (∫ x, ⟪s x,t x⟫ ∂μ) ∧
    (∫ x, |⟪s x,t x⟫| ∂μ) ≤ ‖U.classOf hs‖ * ‖U.classOf ht‖ := by
  have he := inner_pairing (U.sectionIso_ae hs).symm (U.sectionIso_ae ht).symm
  simpa only [toCoords,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map] using he

/-- Changing the chosen frame leaves the original section class in
place. The preceding norm formula makes this a linear isometry. -/
def changeFrame {m' : ℕ} (W : Frame F V m') (μ : Measure M) :
    L2 U μ ≃ₗᵢ[ℝ] L2 W μ where
  toFun q := ⟨q.val⟩
  invFun q := ⟨q.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' q r := by
    obtain ⟨s,hs,rfl⟩ := U.exists_classOf q
    obtain ⟨t,ht,rfl⟩ := U.exists_classOf r
    rw [← U.classOf_add]
    exact W.classOf_add hs ht
  map_smul' c q := by
    obtain ⟨s,hs,rfl⟩ := U.exists_classOf q
    rw [← U.classOf_smul]
    exact W.classOf_smul c hs
  norm_map' q := by
    obtain ⟨s,hs,rfl⟩ := U.exists_classOf q
    exact (W.classOf_norm hs).trans (U.classOf_norm hs).symm

@[simp] theorem changeFrame_classOf {m' : ℕ} (W : Frame F V m') (hs : MemL2 F μ s) :
    U.changeFrame W μ (U.classOf hs) = W.classOf hs := rfl

end Frame

namespace L2

/-- A measurable representative in the actual bundle. It may depend on
the frame, but all integral formulas below allow any a.e. equal version. -/
def representative (q : L2 U μ) : ∀ x, V x := U.fromCoords (U.sectionIso μ q)

theorem mem_representative (q : L2 U μ) : MemL2 F μ q.representative :=
  U.mem_fromCoords (Lp.stronglyMeasurable _).measurable (Lp.memLp _)

@[simp] theorem classOf_representative (q : L2 U μ) :
    U.classOf q.mem_representative = q :=
  (U.sectionIso μ).symm_apply_apply q

theorem represents_iff (q : L2 U μ) (hs : MemL2 F μ s) :
    U.classOf hs = q ↔ ∀ᵐ x ∂μ, s x = q.representative x := by
  rw [← U.classOf_eq_iff hs q.mem_representative,classOf_representative]

theorem norm_representative (q : L2 U μ) (hs : ∀ᵐ x ∂μ, s x = q.representative x) :
    ‖q‖ = (eLpNorm (fun x => ‖s x‖) 2 μ).toReal := by
  have he : (fun x => ‖s x‖) =ᵐ[μ] fun x => ‖q.representative x‖ :=
    hs.mono fun _ hx => congrArg norm hx
  rw [eLpNorm_congr_ae he,← U.classOf_norm q.mem_representative,classOf_representative]

/-- Fibre pairing, integrability and the Cauchy–Schwarz bound. Versions
of the two representatives may be chosen independently. -/
theorem pairing (q r : L2 U μ) (hs : ∀ᵐ x ∂μ, s x = q.representative x)
    (ht : ∀ᵐ x ∂μ, t x = r.representative x) :
    Integrable (fun x => ⟪s x,t x⟫) μ ∧ ⟪q,r⟫ = (∫ x, ⟪s x,t x⟫ ∂μ) ∧
      (∫ x, |⟪s x,t x⟫| ∂μ) ≤ ‖q‖ * ‖r‖ := by
  have hq : U.toCoords s =ᵐ[μ] ⇑(U.sectionIso μ q) :=
    (U.toCoords_ae_iff.mpr hs).trans (EventuallyEq.of_eq (U.toCoords_fromCoords _))
  have hr : U.toCoords t =ᵐ[μ] ⇑(U.sectionIso μ r) :=
    (U.toCoords_ae_iff.mpr ht).trans (EventuallyEq.of_eq (U.toCoords_fromCoords _))
  simpa only [Frame.toCoords,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.norm_map]
    using inner_pairing hq hr

theorem rank_zero (W : Frame F V 0) (μ : Measure M) : Subsingleton (L2 W μ) := by
  constructor
  intro u v
  apply (W.sectionIso μ).injective
  exact Lp.ext (.of_forall fun _ => Subsingleton.elim _ _)

end L2

end Curvature.Hilbert.Sections
