import Curvature.Optical.Alignment.CutEntries
import Curvature.Optical.Alignment.ScreenEnergy
import Curvature.Optical.Alignment.Shear.CutLists
import Curvature.Optical.Alignment.Transport.Cut
import Curvature.Optical.Massive.Arrays.Time.Commute

/-!
# Calculus of the block norm

Tools for Lemma `st:fd115-3:gradients` and the lemmas after it. Lists with square integrable slices
and a bound of the block norm `𝒳_∞` are closed under finite sums, fixed linear maps and
multiplication by scalars with bounded slices in `L^∞ ∩ H¹`. A single slice is a list which is
constant in time. For a smooth field with fixed compact support the bound of the component list
gives the planar norm `𝓑⁰` and the Besov norm on every leaf.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Fourier.ProductL2 (coe_slice slice slice_eq slice_of_ae slice_zero)
open Massive.Arrays (project_map_norm)
open Massive.Multiplier (cost)
open Planar.Bands (Pq comparisonCost fixedRealFourier realFourier)
open Sharp (Cutoff realProject slab time)
open Sharp.Frame (SlabField Smooth)
open Sobolev (L2Class classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {S : ℝ}

/-- A list with square integrable slices whose block norm `𝒳_∞` is at most M. -/
structure BlockBound (C : Cutoff) (S : ℝ) (h : ℝ × R₂ → E) (M : ℝ≥0∞) : Prop where
  slices : ∀ᵐ t ∂time S, MemLp (fun y => h (t,y)) 2 volume
  blocks : realFourier C ⊤ S h ≤ M

/-- A scalar coefficient whose slices satisfy `‖b(t)‖_∞ + ‖∂_yb(t)‖₂ ≤ M`. -/
structure SliceCoefficient (S : ℝ) (b : ℝ × R₂ → ℝ) (M : ℝ) : Prop where
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 fun y => b (t,y)
  size : ∀ t ∈ Icc 0 S, eLpNorm (fun y => b (t,y)) ⊤ volume +
    eLpNorm (classicalGradient fun y => b (t,y)) 2 volume ≤ ENNReal.ofReal M

namespace SliceCoefficient
variable {b : ℝ × R₂ → ℝ} {M N : ℝ}

theorem mono (H : SliceCoefficient S b M) (h : M ≤ N) : SliceCoefficient S b N :=
  ⟨H.smooth,fun t ht => (H.size t ht).trans (ENNReal.ofReal_le_ofReal h)⟩

/-- The coefficient of a single slice, constant in time. -/
theorem static {b : R₂ → ℝ} (hb : ContDiff ℝ 1 b) (h : eLpNorm b ⊤ volume +
    eLpNorm (classicalGradient b) 2 volume ≤ ENNReal.ofReal M) :
    SliceCoefficient 1 (fun z => b z.2) M := ⟨fun _ _ => hb,fun _ _ => h⟩

end SliceCoefficient

namespace BlockBound
variable {C : Cutoff} {h g : ℝ × R₂ → E} {M N : ℝ≥0∞}

theorem mono (H : BlockBound C S h M) (hM : M ≤ N) : BlockBound C S h N :=
  ⟨H.slices,H.blocks.trans hM⟩

/-- Only the values on the closed slab enter. -/
theorem congr (H : BlockBound C S h M) (he : ∀ t ∈ Icc 0 S, ∀ y, g (t,y) = h (t,y)) :
    BlockBound C S g M := by
  have hs : ∀ᵐ t ∂time S, (fun y => g (t,y)) = fun y => h (t,y) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => funext (he t ht)
  refine ⟨?_,le_trans (le_of_eq (tsum_congr fun j => eLpNorm_congr_ae ?_)) H.blocks⟩
  · filter_upwards [hs,H.slices] with t h₁ h₂
    rwa [h₁]
  · filter_upwards [hs,H.slices] with t h₁ h₂
    have h₃ : slice volume g t = slice volume h t :=
      slice_of_ae ((EventuallyEq.of_eq h₁).trans (coe_slice h₂).symm)
    rw [h₃]

theorem map (H : BlockBound C S h M) (L : E →L[ℝ] F) :
    BlockBound C S (fun z => L (h z)) (‖L‖ₑ * M) where
  slices := H.slices.mono fun t ht => L.comp_memLp' ht
  blocks := by
    refine le_trans ?_ (mul_le_mul_right H.blocks _)
    rw [realFourier,realFourier,← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [eLpNorm_exponent_top,eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [H.slices,ae_le_eLpNormEssSup
      (f := fun t => realProject C j (slice volume h t)) (μ := time S)] with t ht hb
    have he : slice volume (fun z => L (h z)) t = L.compLpL 2 volume (slice volume h t) :=
      slice_of_ae ((L.coeFn_compLpL _).trans ((coe_slice ht).mono fun y hy => congrArg L hy)).symm
    rw [he]
    refine le_trans ?_ (mul_le_mul_right hb _)
    have h₁ : ENNReal.ofReal ‖realProject C j (L.compLpL 2 volume (slice volume h t))‖ ≤
        ENNReal.ofReal ‖L‖ * ENNReal.ofReal ‖realProject C j (slice volume h t)‖ := by
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (project_map_norm C L j _)
    simpa only [ofReal_norm] using h₁

theorem add (H : BlockBound C S h M) (G : BlockBound C S g N) :
    BlockBound C S (fun z => h z + g z) (M + N) where
  slices := by
    filter_upwards [H.slices,G.slices] with t h₁ h₂
    exact h₁.add h₂
  blocks := by
    refine le_trans ?_ (add_le_add H.blocks G.blocks)
    rw [realFourier,realFourier,realFourier,← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    have he : (fun t => realProject C j (slice volume (fun z => h z + g z) t)) =ᵐ[time S]
        (fun t => realProject C j (slice volume h t)) +
          fun t => realProject C j (slice volume g t) := by
      filter_upwards [H.slices,G.slices] with t h₁ h₂
      have h₃ : slice volume (fun z => h z + g z) t = slice volume h t + slice volume g t :=
        slice_of_ae ((Lp.coeFn_add _ _).trans ((coe_slice h₁).add (coe_slice h₂))).symm
      rw [h₃,map_add]
      rfl
    rw [eLpNorm_congr_ae he]
    simp only [eLpNorm_exponent_top]
    exact eLpNormEssSup_add_le

theorem zero : BlockBound C S (fun _ : ℝ × R₂ => (0:E)) 0 where
  slices := .of_forall fun _ => MemLp.zero'
  blocks := by
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun j => ?_)
    have he (t : ℝ) : slice volume (fun _ : ℝ × R₂ => (0:E)) t = 0 :=
      slice_of_ae (Lp.coeFn_zero _ _ _).symm
    simp only [he,map_zero]
    exact eLpNorm_zero'

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × R₂ → E}
    (h : ∀ i ∈ s, BlockBound C S (f i) M) :
    BlockBound C S (fun z => ∑ i ∈ s, f i z) (s.card * M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (C := C) (S := S) (E := E)
  | insert i s hi ih =>
    have h₁ := (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    refine h₁.mono (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    ring

theorem neg (H : BlockBound C S h M) : BlockBound C S (fun z => -h z) M := by
  refine (H.map (-(ContinuousLinearMap.id ℝ E))).mono ?_
  refine mul_le_of_le_one_left' ?_
  rw [enorm_neg,← ofReal_norm]
  exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le

/-- Multiplication by a coefficient. -/
theorem mul (H : BlockBound C S h M) {b : ℝ × R₂ → ℝ} {k : ℝ} (B : SliceCoefficient S b k) :
    BlockBound C S (fun z => b z • h z) (ENNReal.ofReal cost * ENNReal.ofReal k * M) where
  slices := by
    filter_upwards [H.slices,ae_restrict_mem measurableSet_Icc] with t h₁ ht
    exact multiply_mem (multiplier_mem (B.smooth t ht) (B.size t ht)).1 h₁
  blocks := (blocks_multiply C B.smooth B.size H.slices).trans (mul_le_mul_right H.blocks _)

variable {ι : Type} [Fintype ι] {f : ℝ × R₂ → EuclideanSpace ℝ ι}

theorem entry (H : BlockBound C S f M) (i : ι) : BlockBound C S (fun z => f z i) M := by
  refine (H.map (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).mono ?_
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_)
  rw [one_mul]
  exact PiLp.norm_apply_le x i

theorem of_entries (h : ∀ i, BlockBound C S (fun z => f z i) M) :
    BlockBound C S f (Fintype.card ι * M) := by
  classical
  let L (i : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  have hL (i : ι) : ‖L i‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => ?_)
    change ‖x • EuclideanSpace.single i (1:ℝ)‖ ≤ 1 * ‖x‖
    rw [norm_smul,PiLp.norm_single,norm_one,mul_one,one_mul]
  have h₁ := sum (Finset.univ : Finset ι) (f := fun i z => L i (f z i))
    fun i _ => ((h i).map (L i)).mono (mul_le_of_le_one_left' (hL i))
  refine h₁.congr fun t _ y => ?_
  refine PiLp.ext fun k => ?_
  simp [L,Finset.sum_apply,Pi.single_apply]

end BlockBound

/-! ### A single slice -/

/-- The block norm of a list which is constant in time is the block norm of its slice. -/
theorem static_blocks (C : Cutoff) {h : R₂ → E} (hh : MemLp h 2 volume) :
    realFourier C ⊤ 1 (fun z : ℝ × R₂ => h z.2) = fixedRealFourier C (hh.toLp h) := by
  have he (t : ℝ) : slice volume (fun z : ℝ × R₂ => h z.2) t = hh.toLp h := slice_eq hh
  have hμ : (time 1 : Measure ℝ) ≠ 0 := by
    intro h₀
    have h₁ : (time 1 : Measure ℝ) univ = 1 := by
      rw [Sharp.time,Measure.restrict_apply_univ,Real.volume_Icc]
      norm_num
    rw [h₀] at h₁
    simp at h₁
  refine tsum_congr fun j => ?_
  simp only [he]
  rw [eLpNorm_exponent_top,eLpNormEssSup_const _ hμ]

theorem BlockBound.static {C : Cutoff} {h : R₂ → E} {M : ℝ≥0∞} (hh : MemLp h 2 volume)
    (hb : fixedRealFourier C (hh.toLp h) ≤ M) : BlockBound C 1 (fun z => h z.2) M :=
  ⟨.of_forall fun _ => hh,(static_blocks C hh).trans_le hb⟩

theorem BlockBound.at_zero {C : Cutoff} {h : R₂ → E} {M : ℝ≥0∞}
    (H : BlockBound C 1 (fun z => h z.2) M) :
    ∃ hh : MemLp h 2 volume, fixedRealFourier C (hh.toLp h) ≤ M := by
  have hμ : (time 1 : Measure ℝ) ≠ 0 := by
    intro h₀
    have h₁ : (time 1 : Measure ℝ) univ = 1 := by
      rw [Sharp.time,Measure.restrict_apply_univ,Real.volume_Icc]
      norm_num
    rw [h₀] at h₁
    simp at h₁
  haveI : NeBot (ae (time 1 : Measure ℝ)) := ae_neBot.mpr hμ
  obtain ⟨_,hh⟩ := H.slices.exists
  exact ⟨hh,(static_blocks C hh).symm.trans_le H.blocks⟩

/-! ### Fields with fixed compact support -/

/-- For a smooth field with fixed compact support the block norm of the component list bounds the
planar norm `𝓑⁰` and the Besov norm on every leaf. -/
theorem compact_field_bounds {K : ℝ} {r : ℕ} (C : Cutoff) (p : Heat.Profiles)
    (A : Planar.Geometry K S) (hS : 0 < S) (hK : 1 ≤ K) (hd : A.Density) {F : SlabField 0 r}
    (hF : Smooth S F) {O : Set R₂} (hO : IsCompact O)
    (h₀ : ∀ z : ℝ × R₂, z.2 ∉ O → A.entries F z = 0) {M : ℝ≥0∞}
    (hb : realFourier C ⊤ S (A.entries F) ≤ M) :
    Pq p ⊤ (A.toSlab hd) F ≤ ENNReal.ofReal (comparisonCost K (0+r) p) * M ∧
    ∀ (t : ℝ) (ht : t ∈ Icc 0 S), leafBesov p (A.leaf t ht) (fun y => F (t,y)) ≤
      ENNReal.ofReal (comparisonCost K (0+r) p) * M := by
  have h₁ := zero_lt_one.trans_le (Planar.Bands.comparisonCost_ge_one p hK (0+r))
  have hs := A.smooth_entries hF
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 S) : MemLp (fun y => A.entries F (t,y)) 2 volume :=
    PlanarTransport.slice_memLp hS hs hO h₀ ht
  constructor
  · have hm : Planar.Bands.MeasurableField S F :=
      Planar.Bands.measurableField_of_slab fun i j => (strip_measurable
        (hF i j).continuousOn).aemeasurable.nullMeasurable
    have ha : Planar.Bands.Admissible (A.toSlab hd) F :=
      (Planar.Bands.admissible_iff _).mpr ((ae_restrict_mem measurableSet_Icc).mono h₂)
    have h := (Planar.Besov.mixed p C A hd (q := ⊤) le_top hm ha).1
    exact ((ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr h₁).ne' ENNReal.ofReal_ne_top).mp
      h).trans (mul_le_mul_right hb _)
  · intro t ht
    refine (leafBesov_le C p (A.leaf t ht) (hd t ht) (h₂ t ht)).trans (mul_le_mul_right ?_ _)
    exact (slice_blocks_le C hS hs.continuousOn hO h₀ h₂ ht).trans hb

end Curvature.Optical.Alignment
