import Curvature.LowReference.LowEstimates
import Curvature.Recovery.AtomData.Bounds
import Curvature.Recovery.AtomData.Waves
import Curvature.Recovery.CapProducts.Scalar

/-!
# Actual word atoms and the finite interval bound

Lemma `st:fd179-1:atoms`. The entries `φ = (d_W B)_l` with `|W| = j` have paths `(φ,Tφ)` and sources
`□φ` in the graph and source spaces of the short data. On every closed cut of positive length the
short waves of the entries, for one strongly measurable version of each corrected source, give the
tuple of signed data for `P_j`. Their bounds are summed to the bounds of `𝓔_j + S_j + P_j`. The
integrated sources `𝓛_j` are finite and additive on adjacent cuts and vanish on single times.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space)
open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_reindex)
open LowReference (hessianSize whole)
open Optical.NormalizedPhase.Interval
open ProductSlab (EntryWave HomForcing chartWeight gradLen hessLen leftOf shortWaveConstant
  stripTime)
open ProductSlab.FixedPhase (capLabels)
open ProductSlab.Impulse (ShortChart ShortData shrink)
open Restart.Completed (Graph HomOne)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

universe u₁ u₂ u₃ u₄

/-- The index `(W,l)` of a scalar entry `(d_W B)_l` with `|W| = j` -/
abbrev EntryIndex (j : ℕ) : Type := (Fin j → Fin 3) × Fin 3 × Fin 4 × Fin 4

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ)

/-- The entries of `d^j B` are the functions `(d_W B)_l` with `|W| = j`. -/
theorem entry_jet (B : Cartan.Potential I M) (j : ℕ) (a : EntryIndex j) :
    (fun p => jet C j (matrices B.B) p a) = entry C B (List.ofFn a.1) a.2 :=
  funext fun p => jet_apply C j p a.1 a.2

theorem grad_length (f : M → ℝ) (p : M) : arrayNorm (grad C (single f) p) = gradLen C f p :=
  (arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit) fun i => C.d f p i)

/-- The leaf norm of a function in terms of its covariant Hessian on the leaf. -/
theorem entryLeaf_eq {f : M → ℝ} (hf : SmoothScalar I f) (s : P.J) : P.slab.entryLeaf f s =
    hessianSize P f s + P.slab.leaves.slice 2 (grad C (time C (single f))) s +
      P.slab.leaves.slice 2 (grad C (single f)) s := by
  have h₁ : P.slab.leaves.slice 2 (single (hessLen C f)) s = hessianSize P f s := by
    rw [slice_single]
    refine congrArg (eLpNorm · 2 _) (funext fun x => ?_)
    refine Eq.trans ?_ (hessian_length C (P.slab.level s) hf x).symm
    rw [hessLen_array]
    exact (arrayNorm_reindex ((Equiv.refl (Fin 3)).prodCongr (Equiv.prodUnique (Fin 3) Unit))
      fun a : Fin 3 × Fin 3 => C.spatialHessian f a.1 a.2 (P.leaf s x)).symm
  have h₂ (u : M → ℝ) : P.slab.leaves.slice 2 (single (gradLen C u)) s =
      P.slab.leaves.slice 2 (grad C (single u)) s := by
    rw [slice_single]
    exact congrArg (eLpNorm · 2 _) (funext fun x => (grad_length u _).symm)
  rw [FramedSlab.entryLeaf,h₁,h₂,h₂]
  rfl

end Leaf

section Tuple

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} {D : ProductSlab.Data S} {Λ' Ks ε M' θ N C_S Kb : ℝ}
  {h : ShortChart D Λ' Ks ε M' θ N} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [SeparableSpace X] {Q : ShortData h C_S Kb X} {j : ℕ}
  {y : EntryIndex j → C(Icc 0 S, Graph (chartWeight θ))} {F : EntryIndex j → HomForcing 0 S}

variable (P B Φ D θ y F) in
/-- The paths and sources of the entries of order `j`. The wave product `D` is the product `P` in
the coordinates `(t,x)` with the same phases. For every entry `φ = (d_W B)_l` with `|W| = j` the
path `(φ,Tφ)` is in `C([0,S];E_*)` and the source `□φ` in `L²([0,S],dt;H)`. The smooth source
represents its class in `L⁶(dx)` at almost every time. -/
structure AtomPaths : Prop where
  same : SameProduct D.toFramed P
  phases : ∀ σ ζ q, D.u σ ζ q = Φ.u σ (place P D.full q,ζ)
  entry : ∀ a : EntryIndex j, ProductSlab.Entry D.toFramed
    (entry C B (List.ofFn a.1) a.2 ∘ place P D.full) (y a) (F a)

variable (P Q y F) in
/-- One strongly measurable version on the time line of the corrected source of every entry, on
every closed cut of positive length -/
structure Versions where
  G : ∀ K : ClosedCut P.J, K.left < K.right → EntryIndex j → ℝ → HomOne
  strong : ∀ K hK a, StronglyMeasurable (G K hK a)
  agrees : ∀ K hK a, G K hK a =ᵐ[stripTime K.left K.right] Q.corrected (windowOf K hK)
    (leftOf (windowOf K hK) (y a),shrink (windowOf K hK).sub (F a))

variable (P Q y F) in
theorem Versions.nonempty : Nonempty (Versions P Q y F) := by
  have k (K : ClosedCut P.J) (hK : K.left < K.right) (a : EntryIndex j) :=
    (Q.cap_series (windowOf K hK) (leftOf (windowOf K hK) (y a))
      (shrink (windowOf K hK).sub (F a))).1
  choose G hG using k
  exact ⟨⟨G,fun K hK a => (hG K hK a).1,fun K hK a => (hG K hK a).2⟩⟩

theorem AtomPaths.path (R : AtomPaths P B Φ D θ y F) (a : EntryIndex j) :
    ProductSlab.Entry D.toFramed ((fun p => jet C j (matrices B.B) p a) ∘ place P D.full) (y a)
      (F a) := by
  rw [entry_jet]
  exact R.entry a

variable [MeasurableSpace M] [BorelSpace M]

/-- The tuple of signed data for `P_j(I)` given by the short waves of the entries. -/
def tuple (R : AtomPaths P B Φ D θ y F) (V : Versions P Q y F) (K : ClosedCut P.J)
    (hK : K.left < K.right) :
    P.slab.Witnesses P.long K Φ.toSignedPhases (jet C j (matrices B.B)) := fun a =>
  haveI := P.secondCountable
  transfer R.same R.phases (fun _ _ _ => rfl) ((potential_smooth B).jet j a) K
    ((R.path a).signedData (V.strong K hK a) (V.agrees K hK a))

variable (R : AtomPaths P B Φ D θ y F) (V : Versions P Q y F)

/-- The conclusions of `st:fd179-1:atoms` at the order `j` with the size `η` and the constant `c`,
for one choice of versions of the corrected sources. -/
structure AtomConclusions (η c : ℝ) : Prop where
  /-- The conclusions of `st:a25-short-atoms:wave` for every entry and every closed cut of positive
  length. They contain the complex identity for the differentiated entry, the identity in the graph
  space and the paired births. -/
  waves : ∀ (K : ClosedCut P.J) (hK : K.left < K.right) (a : EntryIndex j),
    EntryWave Q (entry C B (List.ofFn a.1) a.2 ∘ place P D.full) (y a) (F a) (windowOf K hK)
      (V.G K hK a)
  /-- The signed data have the labels, the coefficients and the budgets of the short waves. -/
  fields : ∀ (K : ClosedCut P.J) (hK : K.left < K.right) (a : EntryIndex j),
    (tuple R V K hK a).labels = capLabels (windowOf K hK) ∧
    HEq (tuple R V K hK a).f
      (Q.signed (windowOf K hK) (leftOf (windowOf K hK) (y a)) (V.G K hK a)) ∧
    (tuple R V K hK a).budget =
      Q.signedBudget (windowOf K hK) (leftOf (windowOf K hK) (y a)) (V.G K hK a)
  /-- `J_j < ∞` on `[0,S]` -/
  bulk : P.slab.sizeJ (whole P) B j < ⊤
  /-- The integral sum `𝓛_j` is finite. -/
  integral : ∀ K : ClosedCut P.J, sourceIntegral P B j K < ⊤ ∧
    ENNReal.ofReal (sourceCost P B j K) = sourceIntegral P B j K
  /-- `𝓛_j` is additive on adjacent closed intervals and zero on single times. -/
  additive : CutAdditive (sourceCost P B j)
  /-- `𝓛_j(I) ≤ √(2(b-a)) J_j(I)` -/
  majorant : ∀ K : ClosedCut P.J, ENNReal.ofReal (sourceCost P B j K) ≤
    ENNReal.ofReal √(2 * (K.right - K.left)) * P.slab.sizeJ K B j
  /-- The three quantities are finite. -/
  finite : ∀ (K : ClosedCut P.J) (hK : K.left < K.right), P.slab.sizeE P.long Φ K B j < ⊤ ∧
    P.slab.sizeS K B j < ⊤ ∧ FramedSlab.sizeP (some (tuple R V K hK)) < ⊤
  /-- Each coefficient integral is finite. -/
  coefficients : ∀ (K : ClosedCut P.J) (hK : K.left < K.right) (a : EntryIndex j),
    ∫⁻ γ, ‖(tuple R V K hK a).f γ‖ₑ ∂(tuple R V K hK a).labels.ν < ⊤
  /-- the bound of order zero -/
  base : j = 0 → ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
      FramedSlab.sizeP (some (tuple R V K hK)) ≤ ENNReal.ofReal (c * η)
  /-- the bound of positive order -/
  positive : 1 ≤ j → ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
      FramedSlab.sizeP (some (tuple R V K hK)) ≤
        ENNReal.ofReal c * (P.slab.sizeD K η j + ENNReal.ofReal (sourceCost P B j K))

variable {R V}

/-- The bound of `st:a25-short-atoms:wave` for every entry in the norms of the framed product. -/
theorem tuple_bound {c : ℝ} (hc : shortWaveConstant Ks Kb Q.C_i Q.M_n ≤ c) (K : ClosedCut P.J)
    (hK : K.left < K.right) (a : EntryIndex j) :
    P.slab.EntryBound P.long Φ K c (tuple R V K hK a).budget
      fun q => jet C j (matrices B.B) q a :=
  entry_bound R.same R.phases Q ((potential_smooth B).jet j a) (R.path a) K hK
    ((R.path a).entryWave (V.strong K hK a) (V.agrees K hK a)) hc

/-- The Bochner memberships of the sources give `J_j < ∞`. -/
theorem sizeJ_finite (h : ShortChart D Λ' Ks ε M' θ N) (R : AtomPaths P B Φ D θ y F) :
    P.slab.sizeJ (whole P) B j < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun w _ => (source_split j w).trans_lt ?_
  exact ENNReal.sum_lt_top.mpr fun l _ =>
    source_finite R.same ((potential_smooth B).jet j (w,l)) h (R.path (w,l))

/-- All conclusions hold once the two bounds are proved. -/
theorem AtomConclusions.of_bounds {η c : ℝ}
    (h₀ : j = 0 → ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
      P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
        FramedSlab.sizeP (some (tuple R V K hK)) ≤ ENNReal.ofReal (c * η))
    (h₁ : 1 ≤ j → ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
      P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
        FramedSlab.sizeP (some (tuple R V K hK)) ≤
          ENNReal.ofReal c * (P.slab.sizeD K η j + sourceIntegral P B j K)) :
    AtomConclusions R V η c := by
  have hJ : P.slab.sizeJ (whole P) B j < ⊤ := sizeJ_finite h R
  have hf (K : ClosedCut P.J) (hK : K.left < K.right) (a : EntryIndex j) :=
    entry_finite R.same R.phases Q ((potential_smooth B).jet j a) (R.path a) K hK
      ((R.path a).entryWave (V.strong K hK a) (V.agrees K hK a))
  refine ⟨fun K hK a => (R.entry a).entryWave (V.strong K hK a) (V.agrees K hK a),
    fun K hK a => ⟨rfl,.rfl,rfl⟩,hJ,fun K => ⟨sourceIntegral_lt_top hJ K,sourceCost_eq hJ K⟩,
    sourceCost_additive hJ,sourceCost_le hJ,fun K hK => ⟨?_,?_,FramedSlab.sizeP_lt_top _⟩,
    fun K hK a => (tuple R V K hK a).finite,h₀,fun hj K hK => ?_⟩
  · haveI := P.secondCountable
    exact (P.slab.energy_sum P.long Φ K j B).trans_lt (ENNReal.sum_lt_top.mpr fun a _ =>
      le_self_add.trans_lt (hf K hK a))
  · haveI := P.secondCountable
    exact (P.slab.endpoint_sum K j B).trans_lt (ENNReal.sum_lt_top.mpr fun a _ =>
      le_add_self.trans_lt (hf K hK a))
  · rw [sourceCost_eq hJ K]
    exact h₁ hj K hK

end Tuple

/-- **Lemma** `st:fd179-1:atoms`. Let `j ∈ ℕ` and `C_l, C_wave, L, C_S, C_H ≥ 1`. There is a
constant `c` depending only on these numbers with the following property. Take a framed product `P`
on `[0,S]` with a potential `B` and phases `Φ`, its short data `Q` at the given `C_wave` and cap
data of the size `η` with the bounds `L, C_S, C_H`. Assume at every cap `D₀ ≤ C_l η` and
`‖∇²B_*‖₂ + ‖dTB_*‖₂ + ‖dB_*‖₂ ≤ C_l η` for every scalar entry `B_*` of B, and `J_0 ≤ C_l η²`.
Let the entries `(d_W B)_l` with `|W| = j` have paths and sources in the graph and source spaces.
Then for every choice of strongly measurable versions of the corrected sources all conclusions hold
on every closed cut of positive length. The constant is `(48+√48) C_l C_wave` for `j = 0` and
`√96 C_j C_wave` for `j ≥ 1`, with the constant `C_j` of `st:a25-cap-data:scalar` for
`C₀ = C_l`. -/
theorem atoms (j : ℕ) {Cl Cw L CS CH : ℝ} (hl : 1 ≤ Cl) (hw : 1 ≤ Cw) (hL : 1 ≤ L) (hS : 1 ≤ CS)
    (hH : 1 ≤ CH) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
      {Φ : FaceFamily I g t} [MeasurableSpace M] [BorelSpace M] {D : ProductSlab.Data S}
      {Λ' Ks ε M' θ N C_S Kb : ℝ} {h : ShortChart D Λ' Ks ε M' θ N} {X : Type u₄}
      [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]
      {Q : ShortData h C_S Kb X} {η : ℝ} {y : EntryIndex j → C(Icc 0 S, Graph (chartWeight θ))}
      {F : EntryIndex j → HomForcing 0 S} (R : AtomPaths P B Φ D θ y F) (V : Versions P Q y F),
      CapSetting P B η L CS CH → shortWaveConstant Ks Kb Q.C_i Q.M_n ≤ Cw →
      (∀ s : P.J, P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (Cl * η)) →
      (∀ (s : P.J) (l : Fin 3 × Fin 4 × Fin 4), hessianSize P (fun p => matrices B.B p l) s +
        P.slab.leaves.slice 2 (grad C (time C (single fun p => matrices B.B p l))) s +
          P.slab.leaves.slice 2 (grad C (single fun p => matrices B.B p l)) s ≤
            ENNReal.ofReal (Cl * η)) →
      P.slab.sizeJ (whole P) B 0 ≤ ENNReal.ofReal (Cl * η ^ 2) → AtomConclusions R V η c := by
  have hl₀ : 0 ≤ Cl := zero_le_one.trans hl
  have hw₀ : 0 ≤ Cw := zero_le_one.trans hw
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨(48 + √48) * Cl * Cw,?_,?_⟩
    · have h₁ : (1:ℝ) ≤ 48 + √48 := by linarith [Real.sqrt_nonneg 48]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hl) hw
    · intro E H M _ _ _ _ _ _ I _ g t C S Λ P B Φ _ _ D Λ' Ks ε M' θ N C_S Kb h X _ _ _ _ Q η y F
        R V hcap hc hD₀ hB hJ₀
      refine .of_bounds (fun _ K hK => ?_) fun h₀ => absurd h₀ (by norm_num)
      refine zero_order (tuple_bound hc K hK) hw₀ hl hcap.positive hcap.small (fun l => ?_) hJ₀
      rw [entryLeaf_eq P (potential_smooth B l)]
      exact hB K.start l
  · obtain ⟨a,ha,hcap⟩ := CapProducts.scalar_data.{u₃,u₁,u₂} j hj Cl L CS CH hl hL hS hH
    refine ⟨√96 * a * Cw,?_,?_⟩
    · have h₁ : (1:ℝ) ≤ √96 := Real.one_le_sqrt.mpr (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ ha) hw
    · intro E H M _ _ _ _ _ _ I _ g t C S Λ P B Φ _ _ D Λ' Ks ε M' θ N C_S Kb h X _ _ _ _ Q η y F
        R V hset hc hD₀ hB hJ₀
      refine .of_bounds (fun h₀ => absurd h₀ hj.ne') fun _ K hK => ?_
      exact positive_order (tuple_bound hc K hK) ha
        (le_add_self.trans (hcap hset K.start (hD₀ K.start)).1)

end Curvature.Recovery.AtomData
