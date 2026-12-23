import Curvature.LowReference.Forcing.LapseProduct
import Curvature.Optical.Lapse.Potential.RemainderPointwise

/-!
# Field (b) of the low intrinsic fields of a normal record

For Lemma `st:fd179-1:lapse`. The every-time conclusions of the remainder lemma give the derivatives
of the potential, both Hessians, the array `H_sc = ΔB + ∑ a_i e_i B` and the remainder `E₀`. Every
entry of the matrices of the potential is a multiple of absolute value at most one of an independent
entry. The bound of `Φ₁₂` gives `S₀`. The bounds of `□U`, summed over the eighteen independent
entries, give `J₀ + ‖G‖_{L²L⁶}`, and the factor `√2` passes to the full arrays.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.JetData

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Harmonic (X)
open Optical.Lapse
open Optical.Lapse.Framed (incl_slab len)
open Optical.NormalizedPhase.Interval
open Recovery (single)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₂" => Aggregation.CapInputs.hilbertModel

variable {S : ℝ} {D : JetData S 2} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- A full array costs at most twice the independent entries in `L²(dV)`. -/
theorem Doubled.bulk_le {W : D.times × X → κ → ℝ} {U : κ' → ChartPoint → ℝ} (h : D.Doubled W U)
    (hU : ∀ b, ContDiffOn ℝ ∞ (U b) (slab S)) :
    D.framedProduct.slab.leaves.bulk W ≤ 2 * D.toFramed.bulk U :=
  (h.bulk hU).trans_le (mul_le_mul' root_le le_rfl)

/-- The derivatives of order zero and one along frame words are the array and its gradient. -/
theorem slice_jets (W : D.times × X → κ → ℝ) (p : ℝ≥0∞) (s : D.framedProduct.J) :
    D.framedProduct.slab.leaves.slice p (Recovery.jet D.euclidean 0 W) s =
        D.framedProduct.slab.leaves.slice p W s ∧
      D.framedProduct.slab.leaves.slice p (Recovery.jet D.euclidean 1 W) s =
        D.framedProduct.slab.leaves.slice p (Recovery.grad D.euclidean W) s :=
  ⟨congrArg (eLpNorm · p _) (funext fun _ => Recovery.jet_zero D.euclidean _),
    congrArg (eLpNorm · p _) (funext fun _ => Recovery.jet_one D.euclidean _)⟩

section Entry

variable {U : κ' → ChartPoint → ℝ} (hU : ∀ a, ContDiffOn ℝ ∞ (U a) (slab S)) {u : ChartPoint → ℝ}
  {r : ℝ} {a : κ'} (hr : |r| ≤ 1) (hu : ∀ y ∈ slab S, u y = r * U a y)

/-- A multiple by a factor of absolute value at most one of a part of an array is shorter. -/
private theorem multiple_le (hr : |r| ≤ 1) {P : κ → ℝ} {Q : κ' → ℝ} {φ : κ → κ'}
    (hφ : Function.Injective φ) (h : ∀ i, P i = r * Q (φ i)) : arrayNorm P ≤ arrayNorm Q := by
  rw [show P = fun i => r * (Q ∘ φ) i from funext h,arrayNorm_smul]
  exact (mul_le_of_le_one_left (DivCurl.arrayNorm_nonneg _) hr).trans (arrayNorm_injective hφ Q)

include hU hu

omit [Fintype κ'] in
/-- The components of the covariant Hessian of a multiple. -/
theorem hessian_multiple {y : ChartPoint} (hy : y ∈ slab S) (hs : ContDiffOn ℝ ∞ u (slab S))
    (i : Fin 3 × Fin 3) :
    D.toFramed.hessArray u i y = r * D.toFramed.hessArray (U a) i y := by
  have h₁ (j : Fin 3) : ∀ z ∈ slab S, D.toFramed.ds u j z = r * D.toFramed.ds (U a) j z :=
    fun z hz => D.toFramed.ds_scale (hU a) hu hz j
  change D.toFramed.entry (D.toFramed.hess u) i.1 i.2 y =
    r * D.toFramed.entry (D.toFramed.hess (U a)) i.1 i.2 y
  rw [D.toFramed.hess_entry hs hy,D.toFramed.hess_entry (hU a) hy,
    D.toFramed.ds_scale (D.toFramed.ds_smooth (hU a) i.2) (h₁ i.2) hy i.1,mul_sub,Finset.mul_sum]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun m _ => ?_)
  rw [h₁ m y hy]
  ring

include hr

/-- The norms of a multiple of an entry of an array are at most those of the array. -/
theorem entry_norms (hs : ContDiffOn ℝ ∞ u (slab S)) (s : D.framedProduct.J) :
    hessianSize D.framedProduct (u ∘ incl) s ≤
        D.toFramed.leafSize s.val 2 (D.toFramed.hessians U) ∧
      D.framedProduct.slab.leaves.slice 2 (Recovery.grad D.euclidean
        (Recovery.time D.euclidean (single (u ∘ incl)))) s ≤
          D.toFramed.leafSize s.val 2 (D.toFramed.d (D.toFramed.dt U)) ∧
      D.framedProduct.slab.leaves.slice 2 (Recovery.grad D.euclidean (single (u ∘ incl))) s ≤
        D.toFramed.leafSize s.val 2 (D.toFramed.d U) := by
  have hp : single (u ∘ incl : D.times × X → ℝ) = D.pulled fun _ : Unit => u := rfl
  refine ⟨?_,?_,?_⟩
  · rw [D.hessianSize_restrict s hs]
    exact Fields.leafSize_mono s.property fun y hy => multiple_le (φ := fun i => (i,a)) hr
      (fun _ _ h => (Prod.mk.inj h).1) fun i => D.hessian_multiple hU hu hy hs i
  · rw [hp,D.time_pulled fun _ => hs,D.grad_pulled (U := D.toFramed.dt fun _ : Unit => u)
      fun _ => D.toFramed.dT_smooth hs,D.slice_pulled]
    refine Fields.leafSize_mono s.property fun y hy => multiple_le
      (φ := fun i : Fin 3 × Unit => (i.1,a)) hr
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 rfl) fun i => ?_
    exact D.toFramed.ds_scale (D.toFramed.dT_smooth (hU a))
      (fun z hz => D.toFramed.dT_scale (hU a) hu hz) hy i.1
  · rw [hp,D.grad_pulled fun _ => hs,D.slice_pulled]
    exact Fields.leafSize_mono s.property fun y hy => multiple_le
      (φ := fun i : Fin 3 × Unit => (i.1,a)) hr
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 rfl) fun i => D.toFramed.ds_scale (hU a) hu hy i.1

end Entry

end Curvature.LowReference.JetData

namespace Curvature.NormalRecord

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Initial.Annulus (Parameters)
open LowReference (WaveEstimates whole whole_mixed)
open Optical.Lapse
open Optical.Lapse.Framed (len)
open Recovery (curlError curvatureField grad jet matrices spatialField time)
open Strategy (Pair)
open Strategy.Slab (skew)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The function `□U` of an independent entry in the array of the potential. -/
theorem box_potentials (a : Fin 3 × Pair) :
    N.datum.framed.box (N.potentials a) = N.waveEntry a.1 a.2.val.1 a.2.val.2 :=
  congrArg N.datum.framed.box (funext fun z => (N.potentialMatrix_pair a.1 a.2 z).symm)

/-- Every scalar entry of the matrices of the potential is a multiple of an independent one. -/
theorem entry_multiple (c : Fin 3 × Fin 4 × Fin 4) : ∃ (r : ℝ) (a : Fin 3 × Pair), |r| ≤ 1 ∧
    ∀ z, Connection.lower (N.potentialMatrix c.1 z) c.2.1 c.2.2 = r * N.potentials a z := by
  obtain ⟨r,q,hr,h⟩ := skew_multiple c.2.1 c.2.2
  refine ⟨Connection.sign c.2.1 * r,(c.1,q),?_,fun z => ?_⟩
  · rwa [abs_mul,abs_sign,one_mul]
  · change Connection.sign c.2.1 * skew (fun q => N.B (c.1,q) (N.product z)) c.2.1 c.2.2 = _
    rw [h,mul_assoc]
    rfl

/-- The arrays of `E₀ = A - curl B` and of its spatial derivatives of order one and two. -/
theorem error_doubled :
    N.jetData.Doubled (curlError N.jetData.euclidean N.reference.entries.B) N.remainder ∧
      N.jetData.Doubled (grad N.jetData.euclidean (curlError N.jetData.euclidean
        N.reference.entries.B)) (N.datum.framed.d N.remainder) ∧
      N.jetData.Doubled (jet N.jetData.euclidean 2 (curlError N.jetData.euclidean
        N.reference.entries.B)) (N.datum.framed.d (N.datum.framed.d N.remainder)) := by
  have he := Recovery.matrices_error N.jetData.euclidean N.reference.entries
  have hE := N.remainder_lowered
  exact ⟨Eq.mp (congrArg (fun W => N.jetData.Doubled W N.remainder) he) hE.value,
    Eq.mp (congrArg (fun W => N.jetData.Doubled (grad N.jetData.euclidean W)
      (N.datum.framed.d N.remainder)) he) hE.gradient,
    Eq.mp (congrArg (fun W => N.jetData.Doubled (jet N.jetData.euclidean 2 W)
      (N.datum.framed.d (N.datum.framed.d N.remainder))) he) hE.second⟩

private theorem len_sum {ι : Type*} [Fintype ι] (V : ι → ChartPoint → ℝ) (y : ChartPoint) :
    len V y ≤ ∑ a, |V a y| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  refine (Finset.sum_congr rfl fun i _ => (sq_abs (V i y)).symm).trans_le ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

variable {N} {CA : ℝ}

/-- The bound of `Φ₁₂(S)` in the original labels. -/
theorem LapseInput.gradient (H : N.LapseInput CA) :
    N.datum.framed.mixed 2 7 (N.datum.framed.d N.potentials) ≤ ENNReal.ofReal (CA * N.q.m) := by
  refine le_trans (le_of_eq ?_) H.b12
  refine Eq.trans ?_ (N.potential.Φ_b12 N.datum.R.phases.fixed N.length.1 le_rfl).symm
  exact N.datum.R.S.framed_mixed N.datum.R.label (U := N.datum.R.S.grad N.B)
    (fun a z hz => N.datum.R.S.framed_D N.datum.R.label (N.potential.smooth a.2)
      (fun _ _ => rfl) hz a.1.succ) 2 7

/-- The norms of the array `□B` over the eighteen independent entries. -/
theorem LapseInput.waves (H : N.LapseInput CA) :
    N.datum.framed.bulk (N.datum.framed.d fun a => N.datum.framed.box (N.potentials a)) +
      N.datum.framed.mixed 2 6 (fun a => N.datum.framed.box (N.potentials a)) ≤
    18 * ENNReal.ofReal (CA * N.q.m ^ 2) := by
  have hs (a : Fin 3 × Pair) :
      ContDiffOn ℝ ∞ (N.datum.framed.box (N.potentials a)) (slab N.S) :=
    N.datum.framed.box_smooth (N.potential_labels a)
  have h₁ : N.datum.framed.bulk
      (N.datum.framed.d fun a => N.datum.framed.box (N.potentials a)) ≤
        ∑ a, N.datum.framed.bulk (N.datum.framed.ds (N.datum.framed.box (N.potentials a))) :=
    Fields.bulk_partial_le _ (N.datum.framed.d_smooth hs)
  have h₂ : N.datum.framed.mixed 2 6 (fun a => N.datum.framed.box (N.potentials a)) ≤
      ∑ a, N.datum.framed.mixed 2 6 (fun _ : Unit => N.datum.framed.box (N.potentials a)) :=
    N.datum.framed.metricFamily.mixed_sum
      (fun a => .of_continuous fun _ => (hs a).continuousOn)
      (fun y _ => (len_sum _ y).trans_eq
        (Finset.sum_congr rfl fun a _ => (Fields.len_unit _ y).symm)) (by norm_num) (by norm_num)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (CA * N.q.m ^ 2))
    fun a _ => ?_).trans_eq ?_
  · obtain ⟨F,hF,h⟩ := H.source a.1 a.2
    rw [Record.sourceSize_eq hF.path hF.realizes] at h
    rw [N.box_potentials a]
    exact h
  · rw [Finset.sum_const,Finset.card_univ,Strategy.Slab.card_potential,nsmul_eq_mul]
    rfl

end Record

private theorem collect {k a K x : ℝ} (hk : 0 ≤ k) (h : k * a ≤ K) (hx : 0 ≤ x) :
    ENNReal.ofReal k * ENNReal.ofReal (a * x) ≤ ENNReal.ofReal (K * x) := by
  rw [← ENNReal.ofReal_mul hk,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hx)

private theorem collect_two {k l a b K x : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : k * a + l * b ≤ K) (hx : 0 ≤ x) : ENNReal.ofReal k * ENNReal.ofReal (a * x) +
      ENNReal.ofReal l * ENNReal.ofReal (b * x) ≤ ENNReal.ofReal (K * x) := by
  rw [← ENNReal.ofReal_mul hk,← ENNReal.ofReal_mul hl,← ENNReal.ofReal_add
    (mul_nonneg hk (mul_nonneg ha hx)) (mul_nonneg hl (mul_nonneg hb hx))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right h hx])

section Estimates

variable {Q : PrefixChoices p} {M d ε C₂ CA K : ℝ} {X : Prefix.{u} Q M d ε}

/-- The separate norms of the potential on a leaf. -/
theorem Prefix.RemainderBounds.parts (R : X.RemainderBounds C₂) {t : ℝ}
    (ht : t ∈ Icc 0 X.record.S) : let B := X.record.datum.framed; let U := X.record.potentials
    let y := ENNReal.ofReal (C₂ * X.record.q.m)
    (B.leafSize t 6 (B.dt U) ≤ y ∧ B.leafSize t 6 (B.d U) ≤ y) ∧
      B.leafSize t 2 (B.d U) ≤ y ∧ B.leafSize t 2 (B.d (B.d U)) ≤ y ∧
        B.leafSize t 2 (B.hessians U) ≤ y ∧ B.leafSize t 2 (B.d (B.dt U)) ≤ y := by
  intro B U y
  obtain ⟨h₁,h₂⟩ := split_le (R.leaf t ht)
  obtain ⟨h₂,-⟩ := split_le h₂
  obtain ⟨h₂,k₄⟩ := split_le h₂
  obtain ⟨h₂,k₃⟩ := split_le h₂
  obtain ⟨k₁,k₂⟩ := split_le h₂
  exact ⟨split_le h₁,k₁,k₂,k₃,k₄⟩

/-- The five slice norms in `N₀` on every leaf. -/
theorem Prefix.RemainderBounds.fields (h₂ : 1 ≤ C₂) (R : X.RemainderBounds C₂)
    (s : X.record.jetData.framedProduct.J) : let D := X.record.jetData
    let ℓ := D.framedProduct.slab.leaves; let B := X.record.reference.entries.B
    ℓ.slice 2 (jet D.euclidean 0 (curvatureField D.euclidean)) s +
      ℓ.slice 2 (jet D.euclidean 1 (spatialField D.euclidean)) s +
      ℓ.slice 2 (jet D.euclidean 0 (time D.euclidean (spatialField D.euclidean))) s +
      ℓ.slice 2 (jet D.euclidean 2 (matrices B)) s +
      ℓ.slice 2 (jet D.euclidean 1 (time D.euclidean (matrices B))) s ≤
        9 * ENNReal.ofReal (C₂ * X.record.q.m) := by
  intro D ℓ B
  have hm : ENNReal.ofReal X.record.q.m ≤ ENNReal.ofReal (C₂ * X.record.q.m) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left X.record.q.m_pos.le h₂)
  have HB := X.record.potential_lowered
  have hb := X.record.normalData.slice_bounds s.property
  obtain ⟨-,-,k₂,-,k₄⟩ := R.parts s.property
  have hr := (X.record.datum.framed.metricFamily.leafSize_le (fun i =>
    (X.record.datum.framed.dT_smooth (X.record.datum.framed.pairs_smooth i)).continuousOn)
      one_le_two s.property).trans X.record.rate_le
  have e₁ := ((D.slice_jets (curvatureField D.euclidean) 2 s).1.trans
    (D.slice_same D.curvature_length 2 s)).trans_le (hb.curvature.trans hm)
  have e₂ := (D.slice_jets (spatialField D.euclidean) 2 s).2.trans_le
    (D.spatial_gradient.slice_le (hb.d_spatial.trans hm))
  have e₃ := (D.slice_jets (time D.euclidean (spatialField D.euclidean)) 2 s).1.trans_le
    (D.spatial_time.slice_le (hr.trans hm))
  have e₄ := (HB.second).slice_le (s := s) k₂
  have e₅ := (D.slice_jets (time D.euclidean (matrices B)) 2 s).2.trans_le
    ((HB.time_gradient X.record.reference.entries.smooth).slice_le k₄)
  refine (add_le_add (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄) e₅).trans_eq ?_
  ring

/-- Field (b) of `st:fd179-1:low` at the intrinsic size `m = Mε` on every prepared prefix. -/
theorem wave_estimates (h₂ : 1 ≤ C₂) (hA : 1 ≤ CA) (R : X.RemainderBounds C₂)
    (H : X.record.LapseInput CA) (hK : 36 * (C₂ + CA) ≤ K) :
    WaveEstimates X.record.jetData.framedProduct X.record.reference.entries K X.record.q.m := by
  have hm₀ : 0 < X.record.q.m := X.record.q.m_pos
  have hq₀ : 0 ≤ X.record.q.m ^ 2 := sq_nonneg _
  have HB := X.record.potential_lowered
  have hV := X.record.reference.entries.smooth
  obtain ⟨g₀,g₁,g₂⟩ := X.record.error_doubled
  refine ⟨fun s => ?_,fun s => ?_,fun c => iSup_le fun s => ?_,?_,?_,iSup_le fun s => ?_⟩
  · obtain ⟨⟨k₁,k₂⟩,k₃,k₄,-,k₆⟩ := R.parts s.property
    refine (add_le_add (add_le_add (add_le_add (LowReference.JetData.meet_two
      (HB.gradient.slice_le k₃) (HB.gradient.slice_le k₂)) ((HB.time_value hV).slice_le k₁))
        (HB.second.slice_le k₄)) ((HB.time_gradient hV).slice_le k₆)).trans ?_
    refine le_trans (le_of_eq ?_) (collect (k := 10) (a := C₂) (by norm_num) (by linarith) hm₀.le)
    rw [ENNReal.ofReal_ofNat]
    ring
  · have h₀ : _ ≤ ENNReal.ofReal (C₂ * X.record.q.m ^ 2) := R.remainder_leaf s.val s.property
    obtain ⟨h₁,k₃⟩ := split_le h₀
    obtain ⟨k₁,k₂⟩ := split_le (split_le h₁).2
    refine (add_le_add (LowReference.JetData.meet_two (g₁.slice_le k₁) (g₁.slice_le k₂))
      (g₂.slice_le k₃)).trans ?_
    refine le_trans (le_of_eq ?_) (collect (k := 6) (a := C₂) (by norm_num) (by linarith) hq₀)
    rw [ENNReal.ofReal_ofNat]
    ring
  · obtain ⟨-,k₁,-,k₃,k₄⟩ := R.parts s.property
    obtain ⟨r,a,hr,hu⟩ := X.record.entry_multiple c
    have hs := (contDiffOn_const.mul (X.record.potential_labels a)).congr fun z _ => hu z
    obtain ⟨e₁,e₂,e₃⟩ := X.record.jetData.entry_norms X.record.potential_labels hr
      (fun y _ => hu y) hs s
    refine (add_le_add (add_le_add (e₁.trans k₃) (e₂.trans k₄)) (e₃.trans k₁)).trans ?_
    refine le_trans (le_of_eq ?_) (collect (k := 3) (a := C₂) (by norm_num) (by linarith) hm₀.le)
    rw [ENNReal.ofReal_ofNat]
    ring
  · have hN : X.record.jetData.framedProduct.slab.sizeN (whole X.record.jetData.framedProduct)
        X.record.reference.entries 0 ≤ 9 * ENNReal.ofReal (C₂ * X.record.q.m) := by
      refine (Finset.sum_range_one _).trans_le (iSup_le fun s => ?_)
      exact R.fields h₂ ((whole X.record.jetData.framedProduct).interval.inclusion
        (whole X.record.jetData.framedProduct).subset s)
    have hS : X.record.jetData.framedProduct.slab.sizeS (whole X.record.jetData.framedProduct)
        X.record.reference.entries 0 ≤ 2 * ENNReal.ofReal (CA * X.record.q.m) := by
      refine (whole_mixed _ 2 7 _).trans_le (le_trans (le_of_eq ?_)
        (HB.gradient.mixed_le H.gradient))
      exact congrArg (eLpNorm · 2 _) (funext fun s => (X.record.jetData.slice_jets _ 7 s).2)
    refine (add_le_add hN hS).trans (le_trans (le_of_eq ?_) (collect_two (k := 9) (l := 2)
      (a := C₂) (b := CA) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        hm₀.le))
    rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  · have hn : X.record.datum.framed.mixed 2 ⊤ X.record.remainder ≤
        ENNReal.ofReal (C₂ * X.record.q.m ^ 2) := by
      refine R.norm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq₀))
      exact mul_le_of_le_one_right (by linarith) (Real.sqrt_le_one.mpr X.record.length.2)
    have hk : X.record.jetData.framedProduct.slab.sizeK (whole X.record.jetData.framedProduct)
        X.record.reference.entries ≤ 2 * ENNReal.ofReal (C₂ * X.record.q.m ^ 2) :=
      (whole_mixed _ 2 ⊤ _).trans_le (g₀.mixed_le hn)
    have hj : X.record.jetData.framedProduct.slab.sizeJ (whole X.record.jetData.framedProduct)
        X.record.reference.entries 0 ≤ 2 * X.record.datum.framed.bulk
          (X.record.datum.framed.d fun a => X.record.datum.framed.box (X.record.potentials a)) := by
      refine (Fintype.sum_unique _).trans_le (le_trans (le_of_eq ?_)
        ((HB.wave_gradient hV).bulk_le (X.record.datum.framed.d_smooth fun a =>
          X.record.datum.framed.box_smooth (X.record.potential_labels a))))
      rw [List.ofFn_zero]
      rfl
    have hg := (HB.wave_value hV).mixed_le (q := 2) (p := 6) le_rfl
    rw [add_assoc]
    refine (add_le_add hk (add_le_add hj hg)).trans ?_
    rw [← mul_add]
    refine (add_le_add le_rfl (mul_le_mul_right H.waves 2)).trans ?_
    refine le_trans (le_of_eq ?_) (collect_two (k := 2) (l := 36) (a := C₂) (b := CA) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith) hq₀)
    rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    ring
  · refine ((HB.spatial hV).value.slice_le (R.wave s.val s.property)).trans ?_
    refine le_trans (le_of_eq ?_) (collect (k := 2) (a := C₂) (by norm_num) (by linarith) hm₀.le)
    rw [ENNReal.ofReal_ofNat]
    rfl

end Estimates

end Curvature.NormalRecord
