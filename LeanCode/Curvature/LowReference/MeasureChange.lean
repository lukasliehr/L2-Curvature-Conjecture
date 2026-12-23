import Curvature.Analysis.Elementary.Calculus
import Curvature.Coulomb.Window.Norms
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Norms and paths for two comparable measures

The general part of Lemma `st:fd180-8:measure`. If each of two measures is at most K times the
other one, the identity on classes is a continuous linear equivalence between their spaces `L^p`,
and between the spaces `H^m` with the same Cartesian weak derivatives. A linear homeomorphism
transfers continuity and all successive norm derivatives. A continuous path on a compact interval
with values in any normed space is strongly measurable, and its norms in time are bounded by the
supremum. This includes the finite intersections of spaces of classes with the sum norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Connection.Buffer (zero)
open Coulomb.Window (SquareTuple W jet_equiv)
open Sobolev (HasWeakPartial L2Class)
open Weighted (JetIndex X)

/-- Each of the two measures is at most K times the other one. -/
structure MeasureComparable {α : Type*} [MeasurableSpace α] (K : ℝ≥0∞) (μ ν : Measure α) :
    Prop where
  finite : K ≠ ⊤
  le : ν ≤ K • μ
  ge : μ ≤ K • ν

namespace MeasureComparable

section Lebesgue

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ ν : Measure α} {K : ℝ≥0∞}

theorem symm (h : MeasureComparable K μ ν) : MeasureComparable K ν μ := ⟨h.finite, h.ge, h.le⟩

theorem ae_le (h : MeasureComparable K μ ν) : ae ν ≤ ae μ :=
  (Measure.absolutelyContinuous_of_le_smul h.le).ae_le

/-- The two measures have the same null sets. -/
theorem ae_eq (h : MeasureComparable K μ ν) : ae ν = ae μ := le_antisymm h.ae_le h.symm.ae_le

/-- The comparison of the extended norms for every exponent, with `1/∞ = 0`. -/
theorem extended_norm (h : MeasureComparable K μ ν) (p : ℝ≥0∞) (f : α → E) :
    eLpNorm f p ν ≤ K ^ (1 / p).toReal * eLpNorm f p μ :=
  eLpNorm_le_of_measure_le_smul h.le

variable [NormedSpace ℝ E]

/-- The identity on classes between `L^p(μ)` and `L^p(ν)`. -/
def lebesgue (h : MeasureComparable K μ ν) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp E p μ ≃L[ℝ] Lp E p ν :=
  ContinuousLinearEquiv.equivOfInverse
    (Lp.LpToLpOfMeasureLeSMul h.finite h.le) (Lp.LpToLpOfMeasureLeSMul h.finite h.ge)
    (fun u => Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.ge _).trans
      ((Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.le u).filter_mono h.symm.ae_le)))
    (fun u => Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.le _).trans
      ((Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.ge u).filter_mono h.ae_le)))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem lebesgue_ae (h : MeasureComparable K μ ν) (u : Lp E p μ) :
    ⇑(h.lebesgue E p u) =ᵐ[ν] ⇑u := Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.le u

theorem lebesgue_symm_ae (h : MeasureComparable K μ ν) (u : Lp E p ν) :
    ⇑((h.lebesgue E p).symm u) =ᵐ[μ] ⇑u := Lp.coeFn_LpToLpOfMeasureLeSMul h.finite h.ge u

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private theorem class_norm (h : MeasureComparable K μ ν) {u : Lp E p μ} {v : Lp E p ν}
    (he : ⇑v =ᵐ[ν] ⇑u) : ‖v‖ ≤ K.toReal ^ (1 / p).toReal * ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae he, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg h.finite) (Lp.eLpNorm_ne_top u))
    (h.extended_norm p u)

/-- The two norms on `L^p` are equivalent with the constant `K^{1/p}`, where `1/∞ = 0`. -/
theorem lebesgue_norm (h : MeasureComparable K μ ν) (u : Lp E p μ) :
    ‖h.lebesgue E p u‖ ≤ K.toReal ^ (1 / p).toReal * ‖u‖ ∧
      ‖u‖ ≤ K.toReal ^ (1 / p).toReal * ‖h.lebesgue E p u‖ :=
  ⟨h.class_norm (h.lebesgue_ae u),
    h.symm.class_norm ((h.lebesgue_ae u).symm.filter_mono h.symm.ae_le)⟩

end Lebesgue

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ν : Measure X} {K : ℝ≥0∞} {r : ℕ}

/-- Lists of classes in `L²(ν)` over the multi-indices of order at most r, with the square sum
norm. -/
abbrev MeasureTuple (ν : Measure X) (r : ℕ) (V : Type*) [NormedAddCommGroup V] :=
  PiLp 2 fun _ : JetIndex r => Lp V 2 ν

/-- The change of the measure in each entry of a list. -/
def tuple (h : MeasureComparable K (volume : Measure X) ν) (r : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SquareTuple r (L2Class 3 V) ≃L[ℝ] MeasureTuple ν r V :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : JetIndex r => L2Class 3 V).trans
    (ContinuousLinearEquiv.piCongrRight fun _ => h.lebesgue V 2)).trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : JetIndex r => Lp V 2 ν).symm

/-- The space `H^r(ν)` with the square sum norm over the Cartesian weak derivatives. -/
def SobolevSpace (h : MeasureComparable K (volume : Measure X) ν) (r : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Submodule ℝ (MeasureTuple ν r V) :=
  (W r V).map ((h.tuple r V).toLinearEquiv : _ →ₗ[ℝ] _)

/-- The identity on classes between `H^r(dx)` and `H^r(ν)`. -/
def sobolev (h : MeasureComparable K (volume : Measure X) ν) (r : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    W r V ≃L[ℝ] h.SobolevSpace r V := (h.tuple r V).submoduleMap (W r V)

/-- The entries represent the same Cartesian weak derivatives. -/
theorem sobolev_ae (h : MeasureComparable K (volume : Measure X) ν) (u : W r V)
    (α : JetIndex r) : ⇑((h.sobolev r V u).val α) =ᵐ[volume] ⇑(W.read α u) :=
  (h.lebesgue_ae (W.read α u)).filter_mono h.symm.ae_le

omit [FiniteDimensional ℝ V] in
private theorem partial_congr {α : Sobolev.MultiIndex 3} {f f' g g' : X → V}
    (h : HasWeakPartial ⊤ α f g) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    HasWeakPartial ⊤ α f' g' := h.congr (ae_restrict_of_ae hf) (ae_restrict_of_ae hg)

/-- The space consists of the lists of weak derivatives of their first entries. -/
theorem sobolev_mem (h : MeasureComparable K (volume : Measure X) ν) (u : MeasureTuple ν r V) :
    u ∈ h.SobolevSpace r V ↔ ∀ α : JetIndex r, HasWeakPartial ⊤ α.val (u (zero r)) (u α) := by
  constructor
  · rintro ⟨w, hw, rfl⟩ α
    have hr (α : JetIndex r) : ⇑(w α) =ᵐ[volume] ⇑(h.tuple r V w α) :=
      ((h.lebesgue_ae (w α)).filter_mono h.symm.ae_le).symm
    exact partial_congr ((W.mem_iff w).mp hw α) (hr _) (hr _)
  · intro hu
    refine ⟨(h.tuple r V).symm u, (W.mem_iff _).mpr fun α => ?_, (h.tuple r V).apply_symm_apply u⟩
    have hr (α : JetIndex r) : ⇑(u α) =ᵐ[volume] ⇑((h.tuple r V).symm u α) :=
      (h.lebesgue_symm_ae (u α)).symm
    exact partial_congr (hu α) (hr _) (hr _)

private theorem square_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ C * b i) :
    √(∑ i, a i ^ 2) ≤ C * √(∑ i, b i ^ 2) := by
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (ha i) (h i) 2

/-- The two square sum norms on `H^r` are equivalent with the constant `K^{1/2}`. -/
theorem sobolev_norm (h : MeasureComparable K (volume : Measure X) ν) (u : W r V) :
    ‖h.sobolev r V u‖ ≤ K.toReal ^ (1 / 2 : ℝ) * ‖u‖ ∧
      ‖u‖ ≤ K.toReal ^ (1 / 2 : ℝ) * ‖h.sobolev r V u‖ := by
  have hp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hC : 0 ≤ K.toReal ^ (1 / 2 : ℝ) := by positivity
  have h₁ : ‖h.sobolev r V u‖ = √(∑ α, ‖h.lebesgue V 2 (W.read α u)‖ ^ 2) :=
    PiLp.norm_eq_of_L2 (h.sobolev r V u).val
  have hn (α : JetIndex r) := h.lebesgue_norm (W.read α u)
  rw [hp] at hn
  rw [h₁, W.norm_eq]
  exact ⟨square_sum hC (fun _ => norm_nonneg _) fun α => (hn α).1,
    square_sum hC (fun _ => norm_nonneg _) fun α => (hn α).2⟩

end Sobolev
end MeasureComparable

/-! ### Transfer of paths -/

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A linear homeomorphism transfers continuity and all successive norm derivatives. -/
theorem transfer_paths (L : E ≃L[ℝ] F) {y : ℝ → E} {I : Set ℝ} :
    (ContinuousOn (fun t => L (y t)) I ↔ ContinuousOn y I) ∧
      ∀ (k : ℕ∞) (u : ℕ → ℝ → E),
        Time.IsJet I k (fun t => L (y t)) (fun j t => L (u j t)) ↔ Time.IsJet I k y u :=
  ⟨L.toHomeomorph.comp_continuousOn_iff y I, fun _ _ => jet_equiv L⟩

end Transfer

/-! ### Finite intersections -/

section Intersection

variable {ι M : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, NormedSpace ℝ (Y i)] [AddCommGroup M] [Module ℝ M]

/-- The intersection of finitely many normed spaces of classes with the sum norm. An element is
a list of members of the spaces with the same class. -/
def Intersection (J : ∀ i, Y i →ₗ[ℝ] M) : Submodule ℝ (PiLp 1 Y) where
  carrier := {u | ∀ i j, J i (u i) = J j (u j)}
  zero_mem' i j := by simp only [PiLp.zero_apply, map_zero]
  add_mem' {u v} hu hv i j := by simp only [PiLp.add_apply, map_add, hu i j, hv i j]
  smul_mem' c u hu i j := by simp only [PiLp.smul_apply, map_smul, hu i j]

variable {J : ∀ i, Y i →ₗ[ℝ] M}

theorem intersection_norm (u : Intersection J) : ‖u‖ = ∑ i, ‖u.val i‖ :=
  PiLp.norm_eq_of_L1 u.val

omit [Fintype ι] in
/-- A path is continuous into the intersection if and only if it is continuous into each space. -/
theorem intersection_continuous {w : ℝ → Intersection J} {I : Set ℝ} :
    ContinuousOn w I ↔ ∀ i, ContinuousOn (fun t => (w t).val i) I := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff,
    (PiLp.homeomorph 1 Y).isInducing.continuousOn_iff, continuousOn_pi]
  rfl

end Intersection

/-- The class of a function in `L^p` as an almost everywhere class. -/
def classMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) (μ : Measure X) :
    Lp E p μ →ₗ[ℝ] (X →ₘ[μ] E) where
  toFun u := u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class of a function in `H^r(ν)`, the first entry of its list of weak derivatives. -/
def MeasureComparable.sobolevClass {ν : Measure X} {K : ℝ≥0∞}
    (h : MeasureComparable K (volume : Measure X) ν) (r : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : h.SobolevSpace r V →ₗ[ℝ] (X →ₘ[ν] V) :=
  (classMap V 2 ν).comp (((PiLp.proj 2 (fun _ : JetIndex r => Lp V 2 ν) (zero r)).comp
    (h.SobolevSpace r V).subtypeL).toLinearMap)

/-! ### Norms in time -/

/-- A continuous path on `[0,S]` with values in a normed space is strongly measurable, its
essential supremum is at most the finite supremum of its norms, and its norm in `L²` of time is at
most `√S` times this supremum. -/
theorem path_norms {Y : Type*} [NormedAddCommGroup Y] {S : ℝ} {w : ℝ → Y}
    (hw : ContinuousOn w (Icc 0 S)) :
    StronglyMeasurable ((Icc 0 S).restrict w) ∧
      AEStronglyMeasurable w (volume.restrict (Icc 0 S)) ∧
      eLpNorm w ⊤ (volume.restrict (Icc 0 S)) ≤ ⨆ t ∈ Icc 0 S, ‖w t‖ₑ ∧
      (⨆ t ∈ Icc 0 S, ‖w t‖ₑ) < ⊤ ∧
      eLpNorm w 2 (volume.restrict (Icc 0 S)) ≤
        ENNReal.ofReal √S * ⨆ t ∈ Icc 0 S, ‖w t‖ₑ := by
  obtain ⟨⟨M, hM⟩, hs⟩ := compact_path (continuousOn_iff_continuous_restrict.mp hw)
  have hb (t : ℝ) (ht : t ∈ Icc 0 S) : ‖w t‖ₑ ≤ ⨆ t ∈ Icc 0 S, ‖w t‖ₑ :=
    le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ‖w t‖ₑ) t ht
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 S), ‖w t‖ₑ ≤ ⨆ t ∈ Icc 0 S, ‖w t‖ₑ :=
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hb)
  refine ⟨hs, hw.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc,
    ?_, ?_, ?_⟩
  · rw [eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ hae
  · refine (iSup₂_le fun t ht => ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM ⟨t, ht⟩)
  · have hS : ENNReal.ofReal S ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal √S := by
      rw [Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, ← one_div]
      rcases le_or_gt 0 S with h | h
      · exact ENNReal.ofReal_rpow_of_nonneg h (by norm_num)
      · rw [ENNReal.ofReal_of_nonpos h.le, ← Real.sqrt_eq_rpow, Real.sqrt_eq_zero_of_nonpos h.le,
          ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    refine (eLpNorm_le_of_ae_enorm_bound hae).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul, hS, mul_comm]

end Curvature.LowReference
