import Curvature.Recovery.BoundedLists
import Curvature.Recovery.Datum.FaceSections
import Curvature.Recovery.Order.LeafCalculus
import Curvature.Recovery.TimeWord.Several

/-!
# The remainder of a word of derivatives and the time derivative

For an entry `f` of `B` and a word `J` of length `j` the remainder `R_J = T d_J f - d_J Tf` is a
list of products of the degree `j + 1` with at least two factors of the types `d^h A`, `d^h A₀`,
`d^h TB` and `d^(h+1) B`. A derivative of such a product is a list of products of the next degree.
This is the input of `st:fd178-1:screen-time` from the time commutator formula.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)
open Leafwise (exponent_two)
open Optical.FixedFace (Dominated)

/-! ### Lists and arrays -/

/-- The norm of a list is at most the number of its terms times the bound of the members. -/
theorem lists_norm {M : Type*} [MeasurableSpace M] {μ : Measure M} {p a : ℝ≥0∞} (hp : 1 ≤ p)
    {S : Set (M → ℝ)} (hS : ∀ f ∈ S, AEStronglyMeasurable f μ ∧ eLpNorm f p μ ≤ a) {N : ℕ}
    {f : M → ℝ} (hf : f ∈ lists S N 1) : eLpNorm f p μ ≤ N * a := by
  obtain ⟨q,c,u,hq,hc,hu,rfl⟩ := hf
  have h : ∀ᵐ x ∂μ, ‖(∑ k, c k • u k) x‖ ≤ ∑ k, |u k x| := .of_forall fun x => by
    rw [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc k)
  refine (extended_sum hp (fun k => (hS _ (hu k)).1.norm) h).trans ?_
  refine (Finset.sum_le_sum fun k _ => (eLpNorm_norm (u k)).trans_le (hS _ (hu k)).2).trans ?_
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hq) a

/-- The entries of an array with distinct labels form a shorter array. -/
theorem sub_length {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ} (he : e.Injective)
    (V : κ → ℝ) : arrayNorm (fun i => V (e i)) ≤ arrayNorm V := by
  refine Real.sqrt_le_sqrt ?_
  exact (Finset.sum_map Finset.univ ⟨e,he⟩ fun a => V a ^ 2).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

theorem entry_length {κ : Type*} [Fintype κ] (V : κ → ℝ) (a : κ) : |V a| ≤ arrayNorm V :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun a => V a ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a))

theorem fourth_exponent : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hölder's inequality with the exponents `4` and `4`. -/
theorem holder_four {M : Type*} [MeasurableSpace M] {μ : Measure M} {f h : M → ℝ}
    (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ) :
    eLpNorm (fun x => f x * h x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm h 4 μ :=
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨fourth_exponent⟩
  (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hh hf : eLpNorm (f • h) 2 μ ≤ _)

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ}

/-! ### Products of factors -/

section Products

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- The entry of `d^h (A,A₀,TB,dB)` with the word `y.1` of length `h` and the index `y.2`. -/
def factor (y : List (Fin 3) × FactorIndex) : x.M → ℝ := dW x.C y.1 fun q => x.factors q y.2

/-- The products of at least two factors with the sum `n` of the degrees `h + 1`. -/
def faceProducts (n : ℕ) : Set (x.M → ℝ) :=
  {F | ∃ z : List (List (Fin 3) × FactorIndex), 2 ≤ z.length ∧
    (z.map fun y => y.1.length + 1).sum = n ∧ F = TimeWord.factors x.factor z}

theorem factor_smooth (y : List (Fin 3) × FactorIndex) : SmoothScalar x.I (x.factor y) :=
  dW_smooth _ _ (x.smooth_factors y.2)

variable {x} {n N : ℕ} {F : x.M → ℝ}

theorem faceProducts_smooth (hF : F ∈ x.faceProducts n) : SmoothScalar x.I F := by
  obtain ⟨z,-,-,rfl⟩ := hF
  exact TimeWord.factors_smooth x.factor_smooth z

/-- A derivative of a product is a list of products of the next degree. -/
theorem faceProducts_derive (hF : F ∈ x.faceProducts n) (i : Fin 3) :
    Connection.D x.I (x.C.e i.succ) F ∈ lists (x.faceProducts (n + 1)) n 1 := by
  obtain ⟨z,hz,hn,rfl⟩ := hF
  have h := TimeWord.factors_derive (P := fun y w => w = [(i :: y.1,y.2)]) (K := 1)
    (X := x.C.e i.succ) x.factor_smooth z fun y _ => Listed.of_mem
      ⟨[(i :: y.1,y.2)],rfl,(TimeWord.factors_single x.factor (i :: y.1,y.2)).symm⟩
  refine Listed.mono h ?_ ?_ le_rfl
  · rintro _ ⟨x₁,y,x₂,_,rfl,rfl,rfl⟩
    refine ⟨_,?_,?_,rfl⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at hz ⊢
      omega
    · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,List.length_cons] at hn ⊢
      omega
  · rw [mul_one,← hn]
    exact TimeWord.length_le_weight (fun y : List (Fin 3) × FactorIndex => y.1.length) z

theorem lists_derive (hF : F ∈ lists (x.faceProducts n) N 1) (i : Fin 3) :
    Connection.D x.I (x.C.e i.succ) F ∈ lists (x.faceProducts (n + 1)) (N * n) 1 := by
  have h := Listed.bind (T := x.faceProducts (n + 1)) (K := n) (β := 1)
    (φ := Connection.D x.I (x.C.e i.succ)) (fun _ c _ hu =>
      action_sum c fun k => faceProducts_smooth (hu k)) hF zero_le_one
        fun G hG => faceProducts_derive hG i
  rwa [one_mul] at h

end Products

/-- The bound of `st:fd178-1:face-products` for a list of factors. -/
theorem faceProducts_norm (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) (j e : ℕ) (F : x.M → ℝ), 1 ≤ j → j ≤ m →
      e = 1 ∨ e = 2 → F ∈ x.faceProducts (j + e) → eLpNorm F (4 / (e:ℝ≥0∞)) (x.face y) ≤
        ENNReal.ofReal c * (ENNReal.ofReal x.η * x.H' j) := by
  obtain ⟨c,hc,h⟩ := face_products.{u₁,u₂,u₃} κ m
  refine ⟨c,hc,fun x y j e F hj hm he hF => ?_⟩
  obtain ⟨z,hz,hn,rfl⟩ := hF
  have hp : TimeWord.factors x.factor z = fun p => ∏ k : Fin z.length, x.factor z[k.val] p :=
    funext fun p => (Fin.prod_univ_fun_getElem z fun y => x.factor y p).symm
  rw [hp]
  exact h x y j e z.length (fun k => z[k.val].1.length) (fun k => x.factor z[k.val]) hj hm he hz
    (fun k => ⟨_,_,rfl,rfl⟩) ((Fin.sum_univ_fun_getElem z fun y => y.1.length + 1).trans hn)

/-! ### The remainder -/

section Remainder

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (W : List (Fin 3)) (b : Fin 3 × Fin 4 × Fin 4)

/-- `R_J = T d_J f - d_J Tf` for the entry `f` of `B` with the index `b` -/
def timeRemainder (p : x.M) : ℝ :=
  x.C.T (dW x.C W fun q => x.B' q b) p - dW x.C W (x.C.T fun q => x.B' q b) p

/-- The commutator formula gives products of at least two factors. -/
theorem timeRemainder_list : x.timeRemainder W b ∈
    lists (x.faceProducts (W.length + 1)) (TimeWord.wordCount W.length * 2) 1 := by
  refine Listed.mono (TimeWord.time_letter (C := x.C) (x.smooth_B' b) W) ?_ le_rfl le_rfl
  rintro _ ⟨X,V,c,hX,hV,-,hc,hs,hn,rfl⟩
  let f : TimeWord.Coefficient → List (Fin 3) × FactorIndex := fun y =>
    (y.word,Fin.cases (.inr (.inl ((),y.row,y.column))) (fun l => .inl (l,y.row,y.column)) y.index)
  have ht (y) (hy : y ∈ X) : y.time = 0 := by
    have := List.single_le_sum (l := X.map TimeWord.Coefficient.time) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hy)
    omega
  have hf (y) (hy : y ∈ X) : y.value x.C = x.factor (f y) := by
    obtain ⟨U,e,μ,α,β⟩ := y
    obtain rfl : e = 0 := ht _ hy
    cases μ using Fin.cases <;> rfl
  have hw : (X.map TimeWord.Coefficient.weight).sum =
      ((X.map f).map fun y => y.1.length + 1).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [TimeWord.Coefficient.weight,ht y hy]
    rfl
  have hl : 1 ≤ X.length := List.length_pos_iff.mpr hX
  have hp (p : x.M) : (X.map fun y => y.value x.C p).prod =
      TimeWord.factors x.factor (X.map f) p := by
    rw [TimeWord.factors,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun y hy => congrFun (hf y hy) p)
  have key (y : List (Fin 3) × FactorIndex) (hy : y.1.length + 1 = V.length + c)
      (he : dW x.C V (x.C.T^[c] fun q => x.B' q b) = x.factor y) :
      (fun p => (X.map fun y => y.value x.C p).prod *
        dW x.C V (x.C.T^[c] fun q => x.B' q b) p) ∈ x.faceProducts (W.length + 1) := by
    refine ⟨X.map f ++ [y],?_,?_,?_⟩
    · rw [List.length_append,List.length_map,List.length_singleton]
      omega
    · rw [List.map_append,List.sum_append,← hw,List.map_singleton,List.sum_singleton,hy,← hn]
      ring
    · rw [TimeWord.factors_append,TimeWord.factors_single,he]
      exact funext fun p => congrArg (· * _) (hp p)
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · obtain ⟨V,i,rfl⟩ : ∃ V' i, V = V' ++ [i] :=
      (List.eq_nil_or_concat' V).resolve_left fun h => by simp [h] at hV
    exact key (V,.inr (.inr (.inr (i,b)))) (by simp) (dW_append ..)
  · exact key (V,.inr (.inr (.inl b))) rfl rfl

theorem timeRemainder_smooth : SmoothScalar x.I (x.timeRemainder W b) :=
  lists_smooth (fun _ => faceProducts_smooth) (x.timeRemainder_list W b)

theorem timeRemainder_nil : x.timeRemainder [] b = 0 := funext fun _ => sub_self _

end Remainder

end ForcingModel

end Curvature.Recovery
