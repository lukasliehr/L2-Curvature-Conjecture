import Curvature.Coulomb.TimeRecord.Rates
import Curvature.Coulomb.TimeRecord.Regularity
import Curvature.Strategy.Provisional.Cut

/-!
# Restriction of the regularity fields to a prefix

For `st:a20-reference-buffer:qualitative`. A framed product over `[0,r]` is a prefix of one over
`[0,S]` if the lapse, the metric and the frame agree on `[0,r] × ℝ³`. By unique one-sided
derivatives all derived fields then agree on this set, at the new cap too. So the continuous paths
and the uniform bounds of the regularity record pass to every prefix. For `r = S` this compares two
label maps with the same values on the closed slab.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSpace)
open Connection.Temporal (InterPath)
open Coulomb.Window (LpPath)
open Harmonic (X)
open LowReference (arrayField slice_congr spaceGradient spaceGradient_congr)
open Optical.Lapse (Framed slab)
open Strategy (Pair)
open Strategy.Provisional (slab_subset within_eqOn)

/-! ### Shorter paths -/

section Paths

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [MeasurableSpace V] {I J : Set ℝ}

theorem lpPath_mono {p : ℝ≥0∞} {v : ℝ → α → V} (h : LpPath I p μ v) (hJ : J ⊆ I) :
    LpPath J p μ v :=
  ⟨fun t ht => h.borel t (hJ ht),fun t ht => h.finite t (hJ ht),fun t ht =>
    (h.continuous t (hJ ht)).mono_left (nhdsWithin_mono t hJ)⟩

theorem interPath_mono {P : Finset ℝ≥0∞} {v : ℝ → α → V} (h : InterPath I P μ v) (hJ : J ⊆ I) :
    InterPath J P μ v :=
  ⟨fun t ht => h.borel t (hJ ht),fun t ht => h.finite t (hJ ht),fun t ht =>
    (h.continuous t (hJ ht)).mono_left (nhdsWithin_mono t hJ)⟩

theorem interPath_congr {P : Finset ℝ≥0∞} {u v : ℝ → α → V} (h : InterPath I P μ u)
    (he : ∀ t ∈ I, u t = v t) : InterPath I P μ v := by
  refine ⟨fun t ht => he t ht ▸ h.borel t ht,fun t ht => he t ht ▸ h.finite t ht,fun t ht => ?_⟩
  refine (h.continuous t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he t ht,he s hs]

end Paths

/-- The product `B'` over `[0,r]` has the lapse, the metric and the frame of B on `[0,r] × ℝ³`. -/
structure Prefix {S r : ℝ} (B : Framed S) (B' : Framed r) : Prop where
  le : r ≤ S
  n : EqOn B'.n B.n (slab r)
  g : EqOn B'.g B.g (slab r)
  e : ∀ μ, EqOn (B'.e μ) (B.e μ) (slab r)

namespace Prefix

variable {S r : ℝ} {B : Framed S} {B' : Framed r} (p : Prefix B B')
include p

theorem mem : r ∈ Ioc 0 S := ⟨B'.length,p.le⟩

theorem subset : slab r ⊆ slab S := slab_subset p.le

theorem within {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ChartPoint → F}
    (hf : ContDiffOn ℝ ∞ f (slab S)) (he : EqOn f' f (slab r)) {z : ChartPoint}
    (hz : z ∈ slab r) : fderivWithin ℝ f' (slab r) z = fderivWithin ℝ f (slab S) z :=
  within_eqOn B p.mem hf he hz

theorem metric : EqOn B'.metric B.metric (slab r) := fun _ hz =>
  congrArg₂ Optical.ClosedData.productForm (p.n hz) (p.g hz)

theorem frame : EqOn B'.frame B.frame (slab r) := fun _ hz =>
  Basis.eq_of_apply_eq fun μ => p.e μ hz

theorem T : EqOn B'.T B.T (slab r) := fun _ hz => congrArg (fun a : ℝ => (a⁻¹,(0:X))) (p.n hz)

theorem Γ : EqOn B'.Γ B.Γ (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.Γ,Optical.Lapse.Fields.Γ,p.within B.metric_smooth p.metric hz,
    p.metric hz]

theorem derivative {Y Y' : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y (slab S))
    (he : EqOn Y' Y (slab r)) {z : ChartPoint} (hz : z ∈ slab r) :
    B'.derivative Y' z = B.derivative Y z := by
  rw [Optical.Lapse.Fields.derivative,Optical.Lapse.Fields.derivative,p.within hY he hz,p.Γ hz,
    he hz]

theorem A (μ : Fin 4) : EqOn (B'.A μ) (B.A μ) (slab r) := fun z hz => by
  ext i j
  change (B'.frame z).repr (B'.derivative (B'.e j) z (B'.e μ z)) i =
    (B.frame z).repr (B.derivative (B.e j) z (B.e μ z)) i
  rw [p.derivative (B.e_smooth j) (p.e j) hz,p.frame hz,p.e μ hz]

theorem conn (μ α β : Fin 4) : EqOn (B'.conn μ α β) (B.conn μ α β) (slab r) := fun _ hz =>
  congrArg (fun U => Connection.lower U α β) (p.A μ hz)

theorem curvature : EqOn B'.curvature B.curvature (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.curvature,Optical.Lapse.Fields.curvature,p.within B.Γ_smooth p.Γ hz,
    p.Γ hz]

theorem R (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) : EqOn (B'.R i) (B.R i) (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.R,Optical.Lapse.Fields.R,Optical.Lapse.Fields.four,
    Optical.Lapse.Fields.four,p.metric hz,p.curvature hz,p.e _ hz,p.e _ hz,p.e _ hz,p.e _ hz]

theorem k {z : ChartPoint} (hz : z ∈ slab r) (u v : ChartSpace) : B'.k z u v = B.k z u v := by
  change -B'.metric z (B'.derivative B'.T z (0,u)) (0,v) =
    -B.metric z (B.derivative B.T z (0,u)) (0,v)
  rw [p.metric hz,p.derivative B.T_smooth p.T hz]

theorem kk (i j : Fin 3) : EqOn (B'.kk i j) (B.kk i j) (slab r) := fun z hz => by
  rw [Framed.kk,Framed.kk,p.k hz,p.e _ hz,p.e _ hz]

theorem density : EqOn B'.density B.density (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.density,Optical.Lapse.Fields.density,p.g hz]

section Arrays

variable {ι : Type*} {U U' : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S))
    (he : ∀ i, EqOn (U' i) (U i) (slab r))
include hU he

theorem full (i : Fin 4 × ι) : EqOn (B'.full U' i) (B.full U i) (slab r) := fun z hz => by
  change fderivWithin ℝ (U' i.2) (slab r) z (B'.e i.1 z) =
    fderivWithin ℝ (U i.2) (slab S) z (B.e i.1 z)
  rw [p.within (hU i.2) (he i.2) hz,p.e _ hz]

theorem d (i : Fin 3 × ι) : EqOn (B'.d U' i) (B.d U i) (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.d,Optical.Lapse.Fields.d,p.within (hU i.2) (he i.2) hz,p.e _ hz]

theorem dt (i : ι) : EqOn (B'.dt U' i) (B.dt U i) (slab r) := fun z hz => by
  rw [Optical.Lapse.Fields.dt,Optical.Lapse.Fields.dt,p.within (hU i) (he i) hz,p.T hz]

end Arrays

section Records

variable {ι : Type*} [Fintype ι] {U U' : ι → ChartPoint → ℝ}

omit [Fintype ι] p in
theorem array_eqOn (he : ∀ i, EqOn (U' i) (U i) (slab r)) :
    EqOn (arrayField U') (arrayField U) (slab r) := fun _ hz =>
  congrArg (WithLp.toLp 2) (funext fun i => he i hz)

theorem path {q : ℝ≥0∞} (h : ArrayPath S q U) (he : ∀ i, EqOn (U' i) (U i) (slab r)) :
    ArrayPath r q U' :=
  lpPath_congr (lpPath_mono h (Icc_subset_Icc_right p.le)) fun _ ht => funext fun _ =>
    (array_eqOn he ⟨ht,mem_univ _⟩).symm

theorem meet {P : Finset ℝ≥0∞} (h : ArrayMeet S P U) (he : ∀ i, EqOn (U' i) (U i) (slab r)) :
    ArrayMeet r P U' :=
  interPath_congr (interPath_mono h (Icc_subset_Icc_right p.le)) fun _ ht => funext fun _ =>
    (array_eqOn he ⟨ht,mem_univ _⟩).symm

/-- Field (1) of the regularity record passes to every prefix. -/
theorem spatial (h : SpatialRecord B) : SpatialRecord B' := by
  have hs := p.subset
  have hA (k : Fin 3 × Pair) : EqOn (B'.pairs k) (B.pairs k) (slab r) := p.conn _ _ _
  have ht : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right p.le
  refine ⟨?_,?_,?_,p.path h.curvature p.R,?_,?_,?_,p.path h.connection hA,
    p.path h.connection_full (p.full B.pairs_smooth hA),?_⟩
  · obtain ⟨Λ,h₁,h₂⟩ := h.comparison
    exact ⟨Λ,h₁,fun z hz v => by rw [p.g hz]; exact h₂ z (hs hz) v⟩
  · exact p.path h.metric fun k z hz => by rw [p.g hz]
  · exact lpPath_congr (lpPath_mono h.density ht) fun t hr => funext fun x =>
      (p.density ⟨hr,mem_univ _⟩).symm
  · obtain ⟨C,hC⟩ := h.curvature_sobolev
    refine ⟨C,fun t hr => ?_⟩
    have h₁ : (fun x : X => arrayField B'.R (t,x)) = fun x => arrayField B.R (t,x) :=
      funext fun x => array_eqOn p.R ⟨hr,mem_univ _⟩
    have h₂ : (fun x : X => spaceGradient (arrayField B'.R) (t,x)) =
        fun x => spaceGradient (arrayField B.R) (t,x) :=
      funext fun x => congrArg (fun f : X → _ => Sobolev.classicalGradient f x) h₁
    rw [h₁,h₂]
    exact hC t (ht hr)
  · obtain ⟨C,hC⟩ := h.second_bounded
    have h₁ : EqOn (arrayField fun k : Fin 3 × Fin 3 => B'.kk k.1 k.2)
        (arrayField fun k => B.kk k.1 k.2) (slab r) := array_eqOn fun k => p.kk k.1 k.2
    exact ⟨C,fun z hz => (congrArg norm (h₁ hz)).trans_le (hC z (hs hz))⟩
  · obtain ⟨C,hC⟩ := h.connection_bounded
    exact ⟨C,fun z hz => (congrArg norm (array_eqOn hA hz)).trans_le (hC z (hs hz))⟩
  · obtain ⟨C,hC⟩ := h.gradient_bounded
    refine ⟨C,fun t hr => ?_⟩
    have h₁ : (fun x : X => arrayField (B'.d B'.pairs) (t,x)) =
        fun x => arrayField (B.d B.pairs) (t,x) :=
      funext fun x => array_eqOn (p.d B.pairs_smooth hA) ⟨hr,mem_univ _⟩
    rw [h₁]
    exact hC t (ht hr)

end Records

end Prefix

end Curvature.Coulomb.TimeRecord
