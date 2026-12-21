import Curvature.Einstein.Filled.Low.Metric
import Curvature.Einstein.Filled.Low.Second

/-!
# The five low-order norms on the closed slab

For Theorem 27.57 use the full ordered first and second arrays, with
no compression to distinct partials in the fibre. The second norm
uses the spatial multi-index sum of squares. Each of the five
suprema is taken separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open EndWaves.Transfer (Window Bound stateRow metricRow gradient velocity)
open Iteration (Domain size pathSize Curve IntersectionPath)
open Weighted (weight)
open Sobolev (classicalGradient axis S₃)
open Ordered (Word array)
open Reduction (State)

def supremum (T : ℝ) (f : ℝ → ℝ) := sSup (f '' Icc (-T) T)

def lowSum (T : ℝ) (g : X → Sym 4) :=
  supremum T (fun t => (eLpNorm (Low.difference g t) 6 volume).toReal) +
    pathSize (Icc (-T) T) 2 (array 1 g) +
    supremum T (fun t => (eLpNorm (weight⁻¹ • Low.difference g t) 2 volume).toReal) +
    supremum T (fun t => (eLpNorm (weight • array 2 g t) 2 volume).toReal) +
    supremum T (fun t => (eLpNorm (weight • array 1 g t) 6 volume).toReal)

structure Table (T : ℝ) (g : X → Sym 4) (M : ℝ) : Prop where
  continuous : IntersectionPath (Icc (-T) T) (Low.difference g)
  first : Curve (Icc (-T) T) ⊤ (array 1 g)
  six : ∀ t ∈ Icc (-T) T, MemLp (Low.difference g t) 6
  metric : ∀ t ∈ Icc (-T) T, MemLp (weight⁻¹ • Low.difference g t) 2
  second : ∀ t ∈ Icc (-T) T, MemLp (weight • array 2 g t) 2
  slope : ∀ t ∈ Icc (-T) T, MemLp (weight • array 1 g t) 6
  bddSix : BddAbove ((fun t => (eLpNorm (Low.difference g t) 6 volume).toReal) '' Icc (-T) T)
  bddFirst : BddAbove ((fun t => size 2 (array 1 g t)) '' Icc (-T) T)
  bddMetric : BddAbove ((fun t =>
    (eLpNorm (weight⁻¹ • Low.difference g t) 2 volume).toReal) '' Icc (-T) T)
  bddSecond : BddAbove ((fun t =>
    (eLpNorm (weight • array 2 g t) 2 volume).toReal) '' Icc (-T) T)
  bddSlope : BddAbove ((fun t =>
    (eLpNorm (weight • array 1 g t) 6 volume).toReal) '' Icc (-T) T)
  bound : lowSum T g ≤ M

theorem Table.weighted {T M : ℝ} {g : X → Sym 4} (h : Table T g M)
    (t : ℝ) (ht : t ∈ Icc (-T) T) :
    (eLpNorm (weight⁻¹ • Low.difference g t) 2 volume).toReal +
      (eLpNorm (array 1 g t) 2 volume).toReal +
      (eLpNorm (weight • array 2 g t) 2 volume).toReal ≤ M := by
  have he {f : ℝ → ℝ} (hb : BddAbove (f '' Icc (-T) T)) :
      f t ≤ supremum T f := le_csSup hb (mem_image_of_mem f ht)
  have ha := ENNReal.toReal_nonneg.trans (he h.bddSix)
  have hb := (Bound.unweighted (h.first.memSobolev 2 ht)).le.trans (he h.bddFirst)
  have hc := he h.bddMetric
  have hd := he h.bddSecond
  have hs := ENNReal.toReal_nonneg.trans (he h.bddSlope)
  unfold supremum at ha hb hc hd hs
  have hh := h.bound
  unfold lowSum supremum pathSize at hh
  linarith only [hh,ha,hb,hc,hd,hs]

namespace Low

def readFirst : State →L[ℝ] Ordered.Array 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word 1 => Reduction.E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w => Reduction.row (w 0))

theorem first_norm (v : State) : ‖readFirst v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Reduction.norm_sq]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun _ => rfl)

theorem first_eq (g : X → Sym 4) (t : ℝ) :
    array 1 g t = readFirst ∘ stateRow g t := by
  funext x
  apply PiLp.ext
  intro w
  have hv := congrFun (StateEquation.state_jet g (point t x)) (w 0)
  apply Reduction.decode.injective
  change Reduction.decode (entryEquiv 4 (Sobolev.directional ((List.ofFn w).map axis) g
    (point t x))) = Reduction.toJet (StateEquation.state g (point t x)) (w 0)
  rw [hv,show List.ofFn w = [w 0] by simp [List.ofFn_succ]]
  exact (entryEquiv 4).symm_apply_apply _

def totalFactor (Λ L C : ℝ) := S₃ + 2 + 2 + secondCost Λ L C + S₃ * (5*C+1)

theorem totalFactor_pos (Λ : ℝ) {L C : ℝ} (hL : 1 ≤ L) (hC : 1 ≤ C) :
    0 < totalFactor Λ L C := by
  have hl := zero_lt_one.trans_le hL
  have hc := zero_lt_one.trans_le hC
  have hs := Sobolev.S₃_pos
  unfold totalFactor secondCost timeCost
  positivity

variable {T t Λ L C M : ℝ} {g : X → Sym 4} (h : Window Λ L T g) (d : Base T M g)
local notation "I" => Icc (-T) T
include h d

theorem first_bound (hu : Curve I ⊤ (stateRow g)) (ht : t ∈ I) :
    size 2 (array 1 g t) ≤ 2*M := by
  have hb (k : ℕ) (hk : k ≤ 1-1) (s : ℝ) (hs : s ∈ I) :
      size (2+1-1-k) (Iteration.timeJet T k (stateRow g) s) ≤ M := by
    have he : k = 0 := by omega
    subst k
    rw [show Iteration.timeJet T 0 (stateRow g) = stateRow g by funext a x; simp [Iteration.timeJet]]
    exact d.low s hs
  have hh := Ordered.array_bound h.time h.domain h.smooth h.slab
    (U := stateRow g) (fun _ _ _ => rfl) hu (i := 1) le_rfl 2 d.nonneg hb
  simpa only [pow_one] using hh.2 t ht

theorem first_six (hc : Energy Λ L C) (hC : 1 ≤ C) (ht : t ∈ I) :
    Bound 6 (weight • array 1 g t) (S₃ * (5*C+1) * M) := by
  rw [first_eq]
  have hs := Weighted.weight_smooth.continuous.smul
    (readFirst.continuous.comp (h.state_smooth ht).continuous)
  refine (weighted_six h d hc hC ht).dominate hs.aestronglyMeasurable fun x => ?_
  rw [Pi.smul_apply',Pi.smul_apply',norm_smul,norm_smul,Function.comp_apply,first_norm]

omit h d in
private theorem sup_norm_le {E : Type*} [NormedAddCommGroup E] {f : Iteration.Field E}
    {p : ℝ≥0∞} (ht : 0 < T) (hf : ∀ s ∈ I, Bound p (f s) M) :
    supremum T (fun s => (eLpNorm (f s) p volume).toReal) ≤ M :=
  csSup_le ((nonempty_Icc.mpr (neg_le_self ht.le)).image _) (by
    rintro _ ⟨s,hs,rfl⟩
    exact (hf s hs).le)

theorem table (hc : Energy Λ L C) (hC : 1 ≤ C)
    (hi : IntersectionPath I (difference g)) (hu : Curve I ⊤ (stateRow g)) :
    Table T g (totalFactor Λ L C * M) := by
  have h₀ {t : ℝ} (ht : t ∈ I) := metric_six h d ht
  have h₁ {t : ℝ} (ht : t ∈ I) := metric_two h d ht
  have h₂ {t : ℝ} (ht : t ∈ I) := second_weight h d hc hC ht
  have h₃ {t : ℝ} (ht : t ∈ I) := first_six h d hc hC ht
  have hv : Curve I ⊤ (array 1 g) :=
    (hu.linear (W := Ordered.Array 1) readFirst).congr (fun t _ x => congrFun (first_eq g t).symm x)
  refine ⟨hi,hv,fun _ ht => (h₀ ht).mem,fun _ ht => (h₁ ht).mem,
    fun _ ht => (h₂ ht).mem,fun _ ht => (h₃ ht).mem,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨S₃*M,by rintro _ ⟨t,ht,rfl⟩; exact (h₀ ht).le⟩
  · exact ⟨2*M,by rintro _ ⟨t,ht,rfl⟩; exact first_bound h d hu ht⟩
  · exact ⟨2*M,by rintro _ ⟨t,ht,rfl⟩; exact (h₁ ht).le⟩
  · exact ⟨secondCost Λ L C * M,by rintro _ ⟨t,ht,rfl⟩; exact (h₂ ht).le⟩
  · exact ⟨S₃ * (5*C+1) * M,by rintro _ ⟨t,ht,rfl⟩; exact (h₃ ht).le⟩
  have hl := Iteration.pathSize_le (u := array 1 g)
    (nonempty_Icc.mpr (neg_le_self h.time.le)) (fun t ht => first_bound h d hu ht)
  have he := add_le_add (add_le_add (add_le_add (add_le_add
    (sup_norm_le h.time (f := difference g) (fun _ ht => h₀ ht)) hl)
    (sup_norm_le h.time (f := fun t => weight⁻¹ • difference g t) (fun _ ht => h₁ ht)))
    (sup_norm_le h.time (f := fun t => weight • array 2 g t) (fun _ ht => h₂ ht)))
    (sup_norm_le h.time (f := fun t => weight • array 1 g t) (fun _ ht => h₃ ht))
  exact he.trans_eq (by unfold totalFactor; ring)

end Low
end Curvature.Einstein.Filled
