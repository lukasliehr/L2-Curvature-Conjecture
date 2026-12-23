import Curvature.Recovery.Order.Faces

/-!
# The bulk volume and the budgets `P_m`

Definition `st:universal-order:setting` (2), the quantity `P_m`. The bulk measure of a slab is
`dV = n dt dμ_t`. A budget witness for a scalar entry of `d^m B` is a signed radial representation
of its spatial derivatives over the cut, for the phases of the slab. The size `P_m` depends on a
selected tuple of witnesses and is infinite without a selection. Restriction to a smaller cut does
not change the labels, the births and the budgets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X)
open SliceMeasurable (timeMeasure)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (hJ : Long J) (K : ClosedCut J)
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {κ : Type*} [Fintype κ]

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace FramedSlab

/-! ### The bulk volume -/

/-- The volume `dV = n dt dμ_t` of a slab. -/
def slabVolume : Measure M :=
  ((h.temporal hJ).joint b₃).withDensity fun p => ENNReal.ofReal (lapse I g t p)

/-- The volume of the slab is its spacetime volume. -/
theorem slabVolume_eq [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : OrthonormalBasis ι ℝ E) : h.slabVolume hJ = (h.temporal hJ).dV a :=
  ((h.temporal hJ).dV_eq_withDensity a b₃).symm

theorem lintegral_slabVolume {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right) =
      ∫⁻ s, ∫⁻ x, F ((h.over K).map s x) * ENNReal.ofReal (lapse I g t ((h.over K).map s x))
        ∂(h.over K).measure s ∂timeMeasure K.interval := by
  let S := h.temporal hJ
  have hA : MeasurableSet (t ⁻¹' Icc K.left K.right) :=
    C.clock.mdifferentiable.continuous.measurable measurableSet_Icc
  have hn : Measurable fun p => ENNReal.ofReal (lapse I g t p) :=
    S.lapse_continuous.measurable.ennreal_ofReal
  have hm := hn.mul (hF.indicator hA)
  rw [← lintegral_indicator hA,slabVolume,
    lintegral_withDensity_eq_lintegral_mul _ hn (hF.indicator hA),S.lintegral_joint b₃ hm]
  have he : ∀ r ∈ J.carrier, (∫⁻ p, ((fun p => ENNReal.ofReal (lapse I g t p)) *
      (t ⁻¹' Icc K.left K.right).indicator F) p ∂S.slice b₃ r) =
      (Icc K.left K.right).indicator
        (fun r => ∫⁻ p, F p * ENNReal.ofReal (lapse I g t p) ∂S.slice b₃ r) r := fun r hr => by
    have hl := S.lintegral_slice b₃ ⟨r,hr⟩ hm
    have ht (x : P ⟨r,hr⟩) : t (j ⟨r,hr⟩ x) = r := S.level ⟨r,hr⟩ x
    refine hl.trans ?_
    by_cases hK : r ∈ Icc K.left K.right
    · rw [indicator_of_mem hK]
      refine Eq.trans (lintegral_congr fun x => ?_)
        (S.lintegral_slice b₃ ⟨r,hr⟩ (hF.mul hn)).symm
      have hq : j ⟨r,hr⟩ x ∈ t ⁻¹' Icc K.left K.right := by
        rw [mem_preimage,ht]
        exact hK
      rw [Pi.mul_apply,indicator_of_mem hq,mul_comm]
      rfl
    · rw [indicator_of_notMem hK]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      have hq : j ⟨r,hr⟩ x ∉ t ⁻¹' Icc K.left K.right := by
        rw [mem_preimage,ht]
        exact hK
      rw [Pi.mul_apply,indicator_of_notMem hq,mul_zero]
  refine (setLIntegral_congr_fun J.connected.measurableSet he).trans ?_
  rw [setLIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_left K.subset,
    ← lintegral_subtype_comap measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  exact S.lintegral_slice b₃ ⟨s.val,K.subset s.property⟩ (hF.mul hn)

/-- The norm of `L²(𝓜_K)` for the restriction of the volume to the cut. -/
theorem bulk_over {U : M → κ → ℝ} (hU : Measurable U) : (h.over K).bulk U =
    eLpNorm (fun p => arrayNorm (U p)) 2
      ((h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,ENNReal.toReal_ofNat,
    h.lintegral_slabVolume hJ K ((measurable_length hU).enorm.pow_const _)]
  rfl

/-- A single time has volume zero. -/
theorem slabVolume_point (s : J) : (h.slabVolume hJ).restrict (t ⁻¹' Icc s.val s.val) = 0 := by
  refine Measure.measure_univ_eq_zero.mp (lintegral_one.symm.trans ?_)
  refine (h.lintegral_slabVolume hJ (.point s) measurable_one).trans ?_
  rw [Leaves.time_single (ClosedCut.point_not_long s),lintegral_zero_measure]

/-! ### Budgets -/

variable (Φ : SignedPhases I g t) (U : M → κ → ℝ)

/-- A selected tuple of budget witnesses over the cut, one for each scalar entry of an array. -/
abbrev Witnesses := ∀ b : κ, SignedData Φ (h.slabVolume hJ) (fun a p => C.e a.succ p) J.carrier
  (Icc K.left K.right) fun p => U p b

variable {h hJ K Φ U}

/-- The sum of the budgets of a tuple of witnesses. It is infinite where no tuple is selected.
For `U = d^m B` this is `P_m`. -/
def sizeP : Option (h.Witnesses hJ K Φ U) → ℝ≥0∞
  | none => ⊤
  | some D => ∑ b, ENNReal.ofReal (D b).budget

omit [BorelSpace M] [SecondCountableTopology M] in
theorem sizeP_lt_top (D : h.Witnesses hJ K Φ U) : sizeP (some D) < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

/-- The witnesses restricted to a smaller cut. -/
def Witnesses.restrict (D : h.Witnesses hJ K Φ U) {K' : ClosedCut J}
    (hK : Icc K'.left K'.right ⊆ Icc K.left K.right) : h.Witnesses hJ K' Φ U :=
  fun b => (D b).restrict hK

omit [BorelSpace M] [SecondCountableTopology M] in
/-- The restriction keeps the labels, the births and the budgets. -/
theorem Witnesses.restrict_size (D : h.Witnesses hJ K Φ U) {K' : ClosedCut J}
    (hK : Icc K'.left K'.right ⊆ Icc K.left K.right) :
    (∀ b, (D.restrict hK b).labels = (D b).labels ∧ HEq (D.restrict hK b).birth (D b).birth) ∧
      sizeP (some (D.restrict hK)) = sizeP (some D) := ⟨fun _ => ⟨rfl,HEq.rfl⟩,rfl⟩

end FramedSlab

end Curvature.Recovery
