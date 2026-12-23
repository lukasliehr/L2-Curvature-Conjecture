import Curvature.Recovery.Datum.EntryProducts
import Curvature.Recovery.ForcingClasses.Products

/-!
# The quadratic time and curl products

Lemma `st:fd178-1:quadratic-T`. Every quadratic product in (T) is a product of two scalar entries of
jets, whose mixed norms are in the tables of the slice and time norms. The table in the lemma lists
exponents with `1/p₁ + 1/p₂ = 1/2` and orders with `i₁ + i₂ = m`, separately for the smallest order
of the coefficient or of `TA₀`, so that the product calculus gives the bound `C η X_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Pointwise Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm)
open ForcingClasses (jet_gradient)
open Generators (curvature quadraticProducts triple)
open Leafwise (exponent_two)
open LapseWords (dW)
open Optical.FixedFace (Dominated)

/-- The derivatives of the order `r` of the members of a set -/
local notation "𝒥" => Generators.jets

variable {κ : ForcingConstants} {m : ℕ} {ι : Type*}

/-! ### Entries of arrays -/

section Entries

variable {x : ForcingModel.{u₁,u₂,u₃} κ m} {S S' : Set (x.M → ℝ)} {U : x.M → ι → ℝ}

/-- Every member of the set is an entry of the array. -/
def EntriesOf (S : Set (x.M → ℝ)) (U : x.M → ι → ℝ) : Prop := ∀ u ∈ S, ∃ b, u = fun y => U y b

theorem EntriesOf.time (h : EntriesOf S U) : EntriesOf (x.C.TSet S) (Recovery.time x.C U) := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨b,rfl⟩ := h u hu
  exact ⟨b,rfl⟩

theorem EntriesOf.jets [Fintype ι] (h : EntriesOf S U) {r : ℕ} :
    ∀ F ∈ 𝒥 x.C r S, ∀ y, |F y| ≤ arrayNorm (jet x.C r U y) := by
  rintro _ ⟨W,rfl,u,hu,rfl⟩ y
  obtain ⟨b,rfl⟩ := h u hu
  exact word_le_jet x.C W U y b

theorem EntriesOf.gradient [Fintype ι] (h : EntriesOf S U) {r : ℕ} :
    ∀ F ∈ 𝒥 x.C r (x.C.dSet S), ∀ y, |F y| ≤ arrayNorm (jet x.C (r + 1) U y) :=
  fun F hF => h.jets F (jet_gradient hF)

variable (x)

theorem space_entries : EntriesOf (x.C.family .space) x.A := by
  rw [x.C.family_space]
  rintro _ ⟨i,α,β,rfl⟩
  exact ⟨(i,α,β),rfl⟩

theorem time_entries : EntriesOf (x.C.family .time) x.A₀ := by
  rw [x.C.family_time]
  rintro _ ⟨α,β,rfl⟩
  exact ⟨((),α,β),rfl⟩

theorem accel_entries : EntriesOf (x.C.family .accel) x.a := by
  rw [x.C.family_accel]
  rintro _ ⟨i,rfl⟩
  exact ⟨i,rfl⟩

theorem triple_entries : EntriesOf (triple x.B.B) x.B' := by
  rintro _ ⟨l,α,β,rfl⟩
  exact ⟨(l,α,β),rfl⟩

/-- The curvature components are the entries of the curvature matrices up to a sign. -/
theorem curvature_jets {r : ℕ} :
    ∀ F ∈ 𝒥 x.C r (curvature x.C), ∀ y, |F y| ≤ arrayNorm (jet x.C r x.R y) := by
  rintro _ ⟨W,rfl,_,⟨μ,ν,α,β,rfl⟩,rfl⟩ y
  have h : (fun p => x.C.metric.four p (x.C.e μ p) (x.C.e ν p) (x.C.e α p) (x.C.e β p)) =
      fun p => Connection.sign α * x.C.F μ ν p α β := funext fun p => x.C.four_eq_F μ ν α β p
  have hs : |Connection.sign α| = 1 := by
    refine Fin.cases ?_ (fun i => ?_) α <;> simp [Connection.sign]
  rw [h,dW_const_mul x.C W _ (x.C.smooth_F μ ν α β) y,abs_mul,hs,one_mul]
  exact word_le_jet x.C W x.R y ((μ,ν),α,β)

end Entries

/-! ### Rows of the table -/

/-- A bound on all leaves as a bound of the supremum in time. -/
theorem LeafBound.length [Fintype ι] {p : ℝ≥0∞} {r i : ℕ}
    {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ}
    {f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞} (hU : ∀ x, SmoothArray x.I (U x))
    (h : LeafBound p r U f) (hf : ∀ x, f x ≤ x.H' i) :
    LengthBound ⊤ p (entryLength U r) fun x => x.X' i :=
  (((h.time ⊤).weaken hf).weaken fun x => x.H_le_X i).length hU

section Rows

variable {r s : ℕ} {S : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)}
  {L : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ}

theorem three_six : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem six_three : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := (add_comm _ _).trans three_six

/-- `4/21 + 13/42 = 1/2` -/
theorem endpoint_exponents : (21/4:ℝ≥0∞)⁻¹ + (42/13)⁻¹ = 2⁻¹ :=
  exponent_two (by simp) (by simp) (by norm_num) (by
    rw [ENNReal.toReal_div,ENNReal.toReal_div]
    norm_num)

/-- `d^r A₀` against a factor of the order `s` with `r + s = m` -/
theorem temporal_pair (h : r + s = m) (h₀ : s ≤ m → LengthBound ⊤ 2 L fun x => x.X' s)
    (h₁ : s + 1 ≤ m → LengthBound ⊤ 6 L fun x => x.X' (s + 1))
    (hS : ∀ x, ∀ F ∈ S x, ∀ y, |F y| ≤ L x y) :
    ProductBound fun x => 𝒥 x.C r (x.C.family .time) * S x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact .pair (i₁ := 0) (p₁ := ⊤) (by simp) (.inl rfl) (.inr rfl) (by simp) (by omega)
      (A₀_time.length fun x => x.smooth_A₀) (h₀ (by omega)) (fun x => (time_entries x).jets) hS
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact .pair three_six (.inr rfl) (.inr rfl) (by simp) (by omega)
      ((A₀_two (p := 3) (by simp) (by omega)).length (fun x => x.smooth_A₀) fun _ => le_rfl)
      (h₁ (by omega)) (fun x => (time_entries x).jets) hS

/-- `d^r a` against `d^s T²B` with `r + s = m` -/
theorem lapse_pair (hm : 1 ≤ m) (h : r + s = m) :
    ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m => 𝒥 x.C r (x.C.family .accel) *
      𝒥 x.C s (x.C.TSet (x.C.TSet (triple x.B.B))) := by
  have hS (x : ForcingModel.{u₁,u₂,u₃} κ m) := ((triple_entries x).time.time).jets (r := s)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : s = m := by omega
    exact .pair (i₁ := 0) (p₁ := ⊤) (by simp) (.inr rfl) (.inl rfl) (by simp) (by omega)
      (a_time.length fun x => x.smooth_a) (((TTB_two hm le_rfl).weaken fun x =>
        x.H_le_X _).length fun x => x.smooth_TTB) (fun x => (accel_entries x).jets) hS
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact .pair three_six (.inr rfl) (.inl rfl) (by simp) (by omega)
      ((a_three (by omega)).length (fun x => x.smooth_a) fun _ => le_rfl)
      (((TTB_six (by omega)).weaken fun x => x.H_le_X _).length fun x => x.smooth_TTB)
      (fun x => (accel_entries x).jets) hS

/-- A factor of the order `r` against `d^s TA₀` with `r + s = m` -/
theorem receiver_pair (h : r + s = m) (h₀ : r = m → LengthBound ⊤ (21/4) L fun x => x.X' r)
    (h₁ : LengthBound ⊤ 6 L fun x => x.X' r) (hS : ∀ x, ∀ F ∈ S x, ∀ y, |F y| ≤ L x y) :
    ProductBound fun x => S x * 𝒥 x.C s (x.C.TSet (x.C.family .time)) := by
  have hT (x : ForcingModel.{u₁,u₂,u₃} κ m) := (time_entries x).time.jets (r := s)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hl : TimeBound 2 (42/13) 0 (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA₀)
        fun x => x.X' 0 :=
      .le_of (fun x => (x.mixed_zero 2 (42/13) x.TA₀).le) (time_norms κ m).TA₀_low
    exact .pair (i₂ := 0) endpoint_exponents (.inr rfl) (.inl rfl) (by simp) (by omega)
      (h₀ (by omega)) (hl.length fun x => x.smooth_TA₀) hS hT
  · exact .pair six_three (.inr rfl) (.inl rfl) (by simp) h.le h₁
      ((V_meet (p := 3) hs (by simp)).length fun x => x.smooth_TA₀) hS hT

/-- `d^r A` against `d^(s+1) A₀` with `r + s = m` -/
theorem connection_product (h : r + s = m) : ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    𝒥 x.C r (x.C.family .space) * 𝒥 x.C (s + 1) (x.C.family .time) :=
  .pair six_three (.inr rfl) (.inr rfl) (by simp) h.le
    ((A_six (by omega)).length (fun x => x.smooth_A) fun _ => le_rfl)
    ((A₀_two (p := 3) (by simp) (by omega)).length (fun x => x.smooth_A₀) fun _ => le_rfl)
    (fun x => (space_entries x).jets) fun x => (time_entries x).jets

/-- `d^r Ta` against `d^s TA` with `r + s = m - 1` -/
theorem time_pair (h : r + s + 1 = m) : ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    𝒥 x.C r (x.C.TSet (x.C.family .accel)) * 𝒥 x.C s (x.C.TSet (x.C.family .space)) := by
  have h₂ : LengthBound ⊤ 6 (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA) s)
      fun x => x.X' (s + 1) :=
    (TA_six (by omega)).length (fun x => x.smooth_TA) fun _ => le_rfl
  have hS (x : ForcingModel.{u₁,u₂,u₃} κ m) := (space_entries x).time.jets (r := s)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hl : TimeBound ⊤ 3 0 (fun x : ForcingModel.{u₁,u₂,u₃} κ m => Recovery.time x.C x.a)
        fun x => x.X' 0 :=
      .le_of (fun x => (x.mixed_zero ⊤ 3 (Recovery.time x.C x.a)).le) (time_norms κ m).Ta_three
    exact .pair (i₁ := 0) three_six (.inr rfl) (.inr rfl) (by simp) (by omega)
      (hl.length fun x => x.smooth_a.time) h₂ (fun x => (accel_entries x).time.jets) hS
  · exact .pair three_six (.inl rfl) (.inr rfl) (by simp) (by omega)
      ((V_meet (p := 3) hr (by simp)).length fun x => x.smooth_TA₀) h₂
      (fun x F hF => (time_entries x).time.jets F
        (ForcingClasses.jet_mono (Generators.T_accel_subset x.C) hF)) hS

/-! ### The families -/

theorem jets_union {x : ForcingModel.{u₁,u₂,u₃} κ m} (T T' : Set (x.M → ℝ)) :
    𝒥 x.C r (T ∪ T') = 𝒥 x.C r T ∪ 𝒥 x.C r T' := by
  ext F
  constructor
  · rintro ⟨W,hW,u,hu | hu,rfl⟩
    exacts [.inl ⟨W,hW,u,hu,rfl⟩,.inr ⟨W,hW,u,hu,rfl⟩]
  · rintro (⟨W,hW,u,hu,rfl⟩ | ⟨W,hW,u,hu,rfl⟩)
    exacts [⟨W,hW,u,.inl hu,rfl⟩,⟨W,hW,u,.inr hu,rfl⟩]

/-- `d^r A₀ d^s (dTB,TA,dA₀,𝐑)` -/
theorem temporal_family (h : r + s = m) : ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    𝒥 x.C r (x.C.family .time) * 𝒥 x.C s (x.C.dSet (x.C.TSet (triple x.B.B)) ∪
      x.C.TSet (x.C.family .space) ∪ x.C.dSet (x.C.family .time) ∪ curvature x.C) := by
  simp only [jets_union,mul_union]
  refine .union (.union (.union ?_ ?_) ?_) ?_
  · refine temporal_pair (L := entryLength (fun x => x.TB) (s + 1)) h (fun hs => ?_) (fun hs => ?_)
      fun x => (triple_entries x).time.gradient
    · exact (TB_two s).length (fun x => x.smooth_TB) fun x => x.N_le_H s
    · exact (TB_six hs).length (fun x => x.smooth_TB) fun _ => le_rfl
  · refine temporal_pair (L := entryLength (fun x => x.TA) s) h (fun hs => ?_) (fun hs => ?_)
      fun x => (space_entries x).time.jets
    · exact (TA_two s).length (fun x => x.smooth_TA) fun x => x.N_le_H s
    · exact (TA_six hs).length (fun x => x.smooth_TA) fun _ => le_rfl
  · refine temporal_pair (L := entryLength (fun x => x.A₀) (s + 1)) h (fun hs => ?_) (fun hs => ?_)
      fun x => (time_entries x).gradient
    · exact (A₀_two (p := 2) (by simp) hs).length (fun x => x.smooth_A₀) fun _ => le_rfl
    · exact (A₀_six hs).length (fun x => x.smooth_A₀) fun _ => le_rfl
  · refine temporal_pair (L := entryLength (fun x => x.R) s) h (fun hs => ?_) (fun hs => ?_)
      fun x => curvature_jets x
    · exact (R_two s).length (fun x => x.smooth_R) fun x => x.N_le_H s
    · exact (R_six hs).length (fun x => x.smooth_R) fun _ => le_rfl

/-- `d^r (A,A₀,dB,TB) d^s TA₀` -/
theorem receiver_family (h : r + s = m) : ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    𝒥 x.C r (x.C.family .space ∪ x.C.family .time ∪ x.C.dSet (triple x.B.B) ∪
      x.C.TSet (triple x.B.B)) * 𝒥 x.C s (x.C.TSet (x.C.family .time)) := by
  obtain ⟨hA,hA₀,hB,hTB⟩ := endpoints.{u₁,u₂,u₃} (κ := κ) (m := m)
  have hr : r ≤ m := by omega
  simp only [jets_union,union_mul]
  refine .union (.union (.union ?_ ?_) ?_) ?_
  · exact receiver_pair (L := entryLength (fun x => x.A) r) h
      (fun hr => by subst hr; exact hA.length (fun x => x.smooth_A) fun _ => le_rfl)
      ((A_six hr).length (fun x => x.smooth_A) fun _ => le_rfl) fun x => (space_entries x).jets
  · exact receiver_pair (L := entryLength (fun x => x.A₀) r) h
      (fun hr => by subst hr; exact hA₀.length (fun x => x.smooth_A₀) fun _ => le_rfl)
      ((A₀_six hr).length (fun x => x.smooth_A₀) fun _ => le_rfl) fun x => (time_entries x).jets
  · exact receiver_pair (L := entryLength (fun x => x.B') (r + 1)) h
      (fun hr => by subst hr; exact hB.length (fun x => x.smooth_B') fun _ => le_rfl)
      ((B_six hr).length (fun x => x.smooth_B') fun _ => le_rfl)
      fun x => (triple_entries x).gradient
  · exact receiver_pair (L := entryLength (fun x => x.TB) r) h
      (fun hr => by subst hr; exact hTB.length (fun x => x.smooth_TB) fun _ => le_rfl)
      ((TB_six hr).length (fun x => x.smooth_TB) fun _ => le_rfl)
      fun x => (triple_entries x).time.jets

end Rows

/-- **Lemma** `st:fd178-1:quadratic-T`. One constant serves all data with the fixed parameters and
all quadratic products in (T). -/
theorem quadratic_time_products (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ F ∈ quadraticProducts x.C x.B.B m,
      x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.X' m) := by
  by_cases hm : 1 ≤ m
  swap
  · exact ⟨1,le_rfl,fun x => (hm x.datum.order).elim⟩
  have h₁ := ProductBound.iUnion fun a : {e : Fin (m + 1) × Fin (m + 1) // e.1.val + e.2.val = m} =>
    ((((temporal_family.{u₁,u₂,u₃} (κ := κ) a.2).union (lapse_pair hm a.2)).union
      (receiver_family a.2)).union (connection_product a.2))
  have h₂ := ProductBound.iUnion
    fun a : {e : Fin (m + 1) × Fin (m + 1) // e.1.val + e.2.val + 1 = m} =>
      time_pair.{u₁,u₂,u₃} (κ := κ) a.2
  refine (h₁.union h₂).mono fun x F hF => ?_
  rcases hF with ⟨r,s,h,hF⟩ | ⟨r,s,h,hF⟩
  · exact .inl (mem_iUnion.mpr ⟨⟨(⟨r,by omega⟩,⟨s,by omega⟩),h⟩,hF⟩)
  · exact .inr (mem_iUnion.mpr ⟨⟨(⟨r,by omega⟩,⟨s,by omega⟩),h⟩,hF⟩)

end Curvature.Recovery.ForcingModel
