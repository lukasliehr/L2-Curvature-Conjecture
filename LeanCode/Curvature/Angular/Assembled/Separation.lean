import Curvature.Angular.Assembled.Centres
import Curvature.Angular.Sphere
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.StdBasis

/-!
# Weighted separation of rational normal tensors

Lemma `st:a17-oriented-gram:coefficients`. The normals on two separated caps are the centre
normals plus increments of size `Λ^{-1/2}`. Every rational monomial in the two normals is a power
of the centre distance times an absolutely convergent series of contractions of Borel tensors on
the slab with powers of the increments. The coefficients do not depend on the two angles, and both
weighted sums of their suprema are bounded by the constants of the text.
-/

open Filter Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Angular.Assembled

/-- The degree weight `sup_l 2^{-l}(1+l)^4`. -/
def degreeWeight : ℝ := ⨆ l : ℕ, (2:ℝ)⁻¹ ^ l * (1 + l) ^ 4

theorem degreeWeight_bdd : BddAbove (range fun l : ℕ => (2:ℝ)⁻¹ ^ l * (1 + l) ^ 4) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two (α := ℝ))).comp
    (tendsto_add_atTop_nat 1)).const_mul 2
  refine (h.congr fun l => ?_).bddAbove_range
  simp only [Function.comp_apply,inv_pow]
  push_cast
  field_simp
  ring

theorem degree_le (l : ℕ) : (2:ℝ)⁻¹ ^ l * (1 + l) ^ 4 ≤ degreeWeight := le_ciSup degreeWeight_bdd l

/-- Halving the radius pays for the weights of degree four. -/
theorem degree_sum {s : ℕ × ℕ → ℝ≥0∞} {ρ R C : ℝ} (hρ : 0 ≤ ρ) (hR : 2 * ρ ≤ R) (hC : 0 ≤ C)
    (hs : ∑' p : ℕ × ℕ, s p * ENNReal.ofReal (R ^ (p.1 + p.2)) ≤ ENNReal.ofReal C) :
    ∑' p : ℕ × ℕ, s p * ENNReal.ofReal (ρ ^ (p.1 + p.2) * (1 + p.1) ^ 4 * (1 + p.2) ^ 4) ≤
      ENNReal.ofReal (C * degreeWeight ^ 2) := by
  have hR₀ : 0 ≤ R := by linarith
  rw [ENNReal.ofReal_mul hC]
  refine le_trans ?_ (mul_le_mul' hs le_rfl)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [mul_assoc (s p) (ENNReal.ofReal (R ^ _)),← ENNReal.ofReal_mul (pow_nonneg hR₀ _)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h₁ : ρ ^ (p.1 + p.2) ≤ (R * 2⁻¹) ^ (p.1 + p.2) := pow_le_pow_left₀ hρ (by linarith) _
  calc _ ≤ (R * 2⁻¹) ^ (p.1 + p.2) * (1 + p.1) ^ 4 * (1 + p.2) ^ 4 := by gcongr
    _ = R ^ (p.1 + p.2) * (((2:ℝ)⁻¹ ^ p.1 * (1 + p.1) ^ 4) * ((2:ℝ)⁻¹ ^ p.2 * (1 + p.2) ^ 4)) := by
        rw [mul_pow,pow_add (2:ℝ)⁻¹]
        ring
    _ ≤ R ^ (p.1 + p.2) * (degreeWeight * degreeWeight) := by
        have h₂ := degree_le p.1
        have h₃ := degree_le p.2
        have h₄ : 0 ≤ degreeWeight := (by positivity : (0:ℝ) ≤ _).trans h₂
        gcongr
    _ = _ := by rw [sq]

section Sizes
variable {X O : Type*} [Fintype O] {k l : ℕ}

/-- The supremum of the Euclidean norm of a coefficient tensor. -/
def euclideanSize (c : X → O → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal √(∑ q : O × (Fin k → Fin 3) × (Fin l → Fin 3), c x q.1 q.2.1 q.2.2 ^ 2)

/-- The bounds for the component absolute sum hold for the Euclidean tensor norm. -/
theorem euclideanSize_le (c : X → O → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ) :
    euclideanSize c ≤ coefficientSize c := by
  refine iSup_mono fun x => ?_
  have h : √(∑ q : O × (Fin k → Fin 3) × (Fin l → Fin 3), c x q.1 q.2.1 q.2.2 ^ 2) ≤
      ∑ q : O × (Fin k → Fin 3) × (Fin l → Fin 3), |c x q.1 q.2.1 q.2.2| := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun q : O × (Fin k → Fin 3) × (Fin l → Fin 3) =>
        |c x q.1 q.2.1 q.2.2|) fun _ _ => abs_nonneg _
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Real.enorm_eq_ofReal_abs]

/-- A contraction is bounded by the component absolute sum and the size of the increments. -/
theorem contract_le (c : (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ) {R : ℝ} {z : Increments}
    (hz : z ∈ box R) :
    ‖contract c z‖ₑ ≤ (∑ I, ∑ J, ‖c I J‖ₑ) * ENNReal.ofReal R ^ (k + l) := by
  have hp {m : ℕ} {v : Fin 3 → ℝ} (hv : ∀ i, |v i| ≤ R) (I : Fin m → Fin 3) :
      ‖∏ a, v (I a)‖ₑ ≤ ENNReal.ofReal R ^ m := by
    have h := list_le hv (List.ofFn I)
    rwa [List.map_ofFn,List.prod_ofFn,List.length_ofFn] at h
  rw [contract,Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [enorm_mul,enorm_mul,pow_add]
  exact mul_le_mul' le_rfl (mul_le_mul' (hp hz.1 I) (hp hz.2 J))

end Sizes

variable {X : Type*} [MeasurableSpace X] {T : X → Type*} [∀ x, AddCommGroup (T x)]
    [∀ x, Module ℝ (T x)] {g : ∀ x, T x → T x → ℝ} {e : ∀ x, Module.Basis (Fin 3) ℝ (T x)}
    {N : Sphere → ∀ x, T x} {Λ A K r₀ c₀ : ℝ} {ν ν' : Sphere} {S S' : Set Sphere}

/-- The hypotheses of the separation lemma. The points `x` range over the slab, `T x` is the
spatial fibre with metric `g x`, the frame `e` is orthonormal and independent of the angle, and
`N ω` is the unit normal at the angle `ω`. The angular supports `S`, `S'` lie in the caps of
radius `c₀/√Λ` about the centres. The chord bounds and the sign hold on the supports and at the
centres. Only the components of the two centre normals need to be Borel. -/
structure SeparatedCaps (g : ∀ x, T x → T x → ℝ) (e : ∀ x, Module.Basis (Fin 3) ℝ (T x))
    (N : Sphere → ∀ x, T x) (Λ A K r₀ c₀ : ℝ) (ν ν' : Sphere) (S S' : Set Sphere) : Prop where
  orthonormal : ∀ x u v, g x u v = ∑ i, (e x).equivFun u i * (e x).equivFun v i
  borel : ∀ i, Measurable fun x => (e x).equivFun (N ν x) i
  borel' : ∀ i, Measurable fun x => (e x).equivFun (N ν' x) i
  unit : ∀ x, ∀ α ∈ S ∪ S' ∪ {ν,ν'}, g x (N α x) (N α x) = 1
  frequency : 1 ≤ Λ
  weight : 0 < A
  chord : 1 ≤ K
  separation : 1 ≤ r₀
  width : 0 < c₀
  margin : 6 * (2 * max 1 (max A K)) * c₀ / r₀ ≤ (100 * K ^ 3)⁻¹
  distance : r₀ ≤ √Λ * ‖(ν : Space) - ν'‖
  cap : ∀ ω ∈ S, ‖(ω : Space) - ν‖ ≤ c₀ / √Λ
  cap' : ∀ ω ∈ S', ‖(ω : Space) - ν'‖ ≤ c₀ / √Λ
  chords : ∀ x, ∀ α ∈ S ∪ S' ∪ {ν,ν'}, ∀ β ∈ S ∪ S' ∪ {ν,ν'},
    K⁻¹ * ‖(α : Space) - β‖ ≤ √(g x (N α x - N β x) (N α x - N β x)) ∧
      √(g x (N α x - N β x) (N α x - N β x)) ≤ K * ‖(α : Space) - β‖
  sign : ∀ x, ∀ α ∈ S ∪ S' ∪ {ν,ν'}, ∀ β ∈ S ∪ S' ∪ {ν,ν'}, 0 ≤ g x (N α x) (N β x)

/-- The frame components of the increments `√Λ(N_ω-N_ν)` and `√Λ(N_ω'-N_ν')`. -/
def increments (e : ∀ x, Module.Basis (Fin 3) ℝ (T x)) (N : Sphere → ∀ x, T x) (Λ : ℝ)
    (ν ν' ω ω' : Sphere) (x : X) : Increments :=
  ((e x).equivFun (√Λ • (N ω x - N ν x)),(e x).equivFun (√Λ • (N ω' x - N ν' x)))

namespace SeparatedCaps
variable (h : SeparatedCaps g e N Λ A K r₀ c₀ ν ν' S S')
include h

theorem gap_sq (x : X) (α β : Sphere) :
    √(g x (N α x - N β x) (N α x - N β x)) ^ 2 =
      ∑ i, ((e x).equivFun (N α x) i - (e x).equivFun (N β x) i) ^ 2 := by
  have he : g x (N α x - N β x) (N α x - N β x) =
      ∑ i, ((e x).equivFun (N α x) i - (e x).equivFun (N β x) i) ^ 2 := by
    simp only [h.orthonormal,map_sub,Pi.sub_apply,sq]
  rw [he,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem unit_sq (x : X) {α : Sphere} (hα : α ∈ S ∪ S' ∪ {ν,ν'}) :
    ∑ i, (e x).equivFun (N α x) i ^ 2 = 1 := by
  simpa only [h.orthonormal,← sq] using h.unit x α hα

theorem scale_pos : 0 < √Λ := Real.sqrt_pos.mpr (zero_lt_one.trans_le h.frequency)

theorem distance_pos : 0 < ‖(ν : Space) - ν'‖ := by
  have h₀ : 0 < √Λ * ‖(ν : Space) - ν'‖ := by linarith [h.separation,h.distance]
  exact (pos_iff_pos_of_mul_pos h₀).mp h.scale_pos

theorem centres : Centres (fun x => (e x).equivFun (N ν x)) (fun x => (e x).equivFun (N ν' x))
    K ‖(ν : Space) - ν'‖ √Λ (2 * max 1 (max A K) * c₀) := by
  have hν : ν ∈ S ∪ S' ∪ {ν,ν'} := by simp
  have hν' : ν' ∈ S ∪ S' ∪ {ν,ν'} := by simp
  have hB : 0 < 2 * max 1 (max A K) * c₀ :=
    mul_pos (mul_pos two_pos (lt_max_of_lt_left one_pos)) h.width
  have hr : 0 < r₀ := zero_lt_one.trans_le h.separation
  refine ⟨h.chord,h.distance_pos,?_,h.scale_pos,hB,?_,h.borel,h.borel',
    fun x => h.unit_sq x hν,fun x => h.unit_sq x hν',fun x => ?_,fun x => ?_,fun x => ?_⟩
  · have := norm_sub_le (ν : Space) ν'
    rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere] at this
    linarith
  · refine le_trans ?_ h.margin
    calc _ ≤ 6 * (2 * max 1 (max A K) * c₀ / r₀) := by
          gcongr
          exact h.distance
      _ = _ := by ring
  · rw [← h.gap_sq]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans h.chord))
      (norm_nonneg _)) (h.chords x ν hν ν' hν').1 2
  · rw [← h.gap_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.chords x ν hν ν' hν').2 2
  · rw [← h.orthonormal]
    exact h.sign x ν hν ν' hν'

/-- The components of the increments are at most `K c₀`. -/
theorem increments_mem (x : X) {ω ω' : Sphere} (hω : ω ∈ S) (hω' : ω' ∈ S') :
    increments e N Λ ν ν' ω ω' x ∈ box (K * c₀) := by
  have hK : 0 ≤ K := zero_le_one.trans h.chord
  have hs := h.scale_pos
  have hb {α β : Sphere} (hα : α ∈ S ∪ S' ∪ {ν,ν'}) (hβ : β ∈ S ∪ S' ∪ {ν,ν'})
      (hd : ‖(α : Space) - β‖ ≤ c₀ / √Λ) (i : Fin 3) :
      |(e x).equivFun (√Λ • (N α x - N β x)) i| ≤ K * c₀ := by
    have he := entry_le (v := fun i => (e x).equivFun (N α x) i - (e x).equivFun (N β x) i)
      (mul_nonneg hK (norm_nonneg _)) (h.gap_sq x α β ▸
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.chords x α hα β hβ).2 2) i
    rw [map_smul,Pi.smul_apply,smul_eq_mul,map_sub,Pi.sub_apply,abs_mul,abs_of_pos hs]
    calc _ ≤ √Λ * (K * (c₀ / √Λ)) := by
          gcongr
          exact he.trans (by gcongr)
      _ = K * c₀ := by field_simp
  exact ⟨hb (by simp [hω]) (by simp) (h.cap ω hω),hb (by simp [hω']) (by simp) (h.cap' ω' hω')⟩

theorem mem_box (x : X) {ω ω' : Sphere} (hω : ω ∈ S) (hω' : ω' ∈ S') :
    increments e N Λ ν ν' ω ω' x ∈ box (2 * max 1 (max A K) * c₀) := by
  have hB : K * c₀ ≤ 2 * max 1 (max A K) * c₀ := by
    have h₁ : K ≤ max 1 (max A K) := (le_max_right _ _).trans (le_max_right _ _)
    have h₂ := h.width
    have h₃ := h.chord
    gcongr
    linarith
  have hm := h.increments_mem x hω hω'
  exact ⟨fun i => (hm.1 i).trans hB,fun i => (hm.2 i).trans hB⟩

omit [MeasurableSpace X] h in
theorem moved_increment {σ ω : Sphere} (hs : 0 < √Λ) (x : X) :
    moved ((e x).equivFun (N σ x)) √Λ ((e x).equivFun (√Λ • (N ω x - N σ x))) =
      (e x).equivFun (N ω x) := by
  funext i
  rw [moved,map_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hs.ne',map_sub,Pi.sub_apply]
  ring

/-- The signs `q < 0 < h` on the support product. -/
theorem signs (x : X) {ω ω' : Sphere} (hω : ω ∈ S) (hω' : ω' ∈ S') :
    g x (N ω x) (N ω' x) - 1 < 0 ∧ 0 < 1 - g x (N ω x) (N ω' x) ^ 2 := by
  have hp := h.centres.positive x (h.mem_box x hω hω')
  simp only [increments,moved_increment h.scale_pos] at hp
  rw [halfSquare_unit h.distance_pos.ne' (h.unit_sq x (by simp [hω]))
    (h.unit_sq x (by simp [hω'])),← h.orthonormal] at hp
  have hq := mul_pos (pow_pos h.distance_pos 2) hp.1
  rw [halfSquare_unit h.distance_pos.ne' (h.unit_sq x (by simp [hω]))
    (h.unit_sq x (by simp [hω'])),← h.orthonormal] at hq
  exact ⟨by linarith,by nlinarith [mul_pos hq hp.2]⟩

/-- The separation of a rational normal monomial. The output slots are indexed by
`J : Fin o → Fin 3`. The series converges absolutely, since it is a convergent unordered sum of
real numbers. -/
theorem expansion {o : ℕ} (M : NormalMonomial o) :
    ∃ c : ∀ k l : ℕ, X → (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ,
      (∀ k l J I I', Measurable fun x => c k l x J I I') ∧
      (∀ x, ∀ ω ∈ S, ∀ ω' ∈ S', ∀ J, HasSum
        (fun p : ℕ × ℕ => ‖(ν : Space) - ν'‖ ^ M.power *
          contract (c p.1 p.2 x J) (increments e N Λ ν ν' ω ω' x))
        (M.value (g x) (fun u => (e x).equivFun u) (N ω x) (N ω' x) J)) ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) *
          ENNReal.ofReal ((2 * max 1 (max A K) * c₀) ^ (p.1 + p.2)) ≤ ENNReal.ofReal (M.bound K) ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) *
          ENNReal.ofReal ((A * c₀) ^ (p.1 + p.2) * (1 + p.1) ^ 4 * (1 + p.2) ^ 4) ≤
        ENNReal.ofReal (M.bound K * degreeWeight ^ 2) := by
  obtain ⟨c,hm,hs,hF⟩ := h.centres.expansion M
  have hK := h.chord
  have hs' : ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) *
      ENNReal.ofReal ((2 * max 1 (max A K) * c₀) ^ (p.1 + p.2)) ≤ ENNReal.ofReal (M.bound K) := by
    simpa only [ENNReal.ofReal_pow h.centres.radius.le] using hs
  refine ⟨c,hm,fun x ω hω ω' hω' J => ?_,hs',
    degree_sum (mul_nonneg h.weight.le h.width.le) ?_ (by unfold NormalMonomial.bound; positivity)
      hs'⟩
  · have hv := M.value_frame (e x).equivFun.toLinearMap (h.orthonormal x) (N ω x) (N ω' x) J
    simp only [LinearEquiv.coe_coe] at hv
    rw [hv,M.value_eq h.distance_pos.ne' (h.unit_sq x (by simp [hω])) (h.unit_sq x (by simp [hω']))]
    have hz := (hF x J _ (h.mem_box x hω hω')).mul_left (‖(ν : Space) - ν'‖ ^ M.power)
    simpa only [increments,moved_increment h.scale_pos] using hz
  · have h₁ : A ≤ max 1 (max A K) := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [h.width]

/-- Finite sums of monomials with the same output slots. Every monomial keeps its own power of the
centre distance, and the bounds are added. -/
theorem finite_sum {ι : Type*} [Fintype ι] {o : ℕ} (M : ι → NormalMonomial o) :
    ∃ c : ∀ k l : ℕ, X → (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ,
      (∀ k l J I I', Measurable fun x => c k l x J I I') ∧
      (∀ x, ∀ ω ∈ S, ∀ ω' ∈ S', ∀ J, HasSum
        (fun p : ℕ × ℕ => contract (c p.1 p.2 x J) (increments e N Λ ν ν' ω ω' x))
        (∑ i, (M i).value (g x) (fun u => (e x).equivFun u) (N ω x) (N ω' x) J)) ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) *
          ENNReal.ofReal ((2 * max 1 (max A K) * c₀) ^ (p.1 + p.2)) ≤
        ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power * (M i).bound K) ∧
      ∑' p : ℕ × ℕ, coefficientSize (c p.1 p.2) *
          ENNReal.ofReal ((A * c₀) ^ (p.1 + p.2) * (1 + p.1) ^ 4 * (1 + p.2) ^ 4) ≤
        ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power *
          ((M i).bound K * degreeWeight ^ 2)) := by
  choose c hm hF hs hs' using fun i => h.expansion (M i)
  have hθ (i : ι) : 0 ≤ ‖(ν : Space) - ν'‖ ^ (M i).power := zpow_nonneg (norm_nonneg _) _
  have hsize (p : ℕ × ℕ) : coefficientSize (fun x J I I' =>
      ∑ i, ‖(ν : Space) - ν'‖ ^ (M i).power * c i p.1 p.2 x J I I') ≤
      ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power) * coefficientSize (c i p.1 p.2) := by
    refine iSup_le fun x => ?_
    calc _ ≤ ∑ J, ∑ I, ∑ I', ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power) *
          ‖c i p.1 p.2 x J I I'‖ₑ := by
          refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun I _ =>
            Finset.sum_le_sum fun I' _ => (enorm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => by
            rw [enorm_mul,Real.enorm_eq_ofReal (hθ i)]
      _ = ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power) *
          ∑ J, ∑ I, ∑ I', ‖c i p.1 p.2 x J I I'‖ₑ := by
          simp only [Finset.mul_sum]
          exact (Finset.sum_congr rfl fun J _ => (Finset.sum_congr rfl fun I _ =>
            Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl
          (le_iSup (fun x => ∑ J, ∑ I, ∑ I', ‖c i p.1 p.2 x J I I'‖ₑ) x)
  have hsum {w : ℕ × ℕ → ℝ≥0∞} {C : ι → ℝ}
      (hw : ∀ i, ∑' p, coefficientSize (c i p.1 p.2) * w p ≤ ENNReal.ofReal (C i)) :
      ∑' p : ℕ × ℕ, coefficientSize (fun x J I I' =>
        ∑ i, ‖(ν : Space) - ν'‖ ^ (M i).power * c i p.1 p.2 x J I I') * w p ≤
      ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power * C i) := by
    calc _ ≤ ∑' p : ℕ × ℕ, ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power) *
          (coefficientSize (c i p.1 p.2) * w p) := by
          refine ENNReal.tsum_le_tsum fun p => (mul_le_mul' (hsize p) le_rfl).trans_eq ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i, ENNReal.ofReal (‖(ν : Space) - ν'‖ ^ (M i).power) *
          ∑' p : ℕ × ℕ, coefficientSize (c i p.1 p.2) * w p := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          simp only [ENNReal.tsum_mul_left]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [ENNReal.ofReal_mul (hθ i)]
          exact mul_le_mul' le_rfl (hw i)
  refine ⟨fun k l x J I I' => ∑ i, ‖(ν : Space) - ν'‖ ^ (M i).power * c i k l x J I I',
    fun k l J I I' => Finset.measurable_fun_sum _ fun i _ => (hm i k l J I I').const_mul _,
    fun x ω hω ω' hω' J => ?_,hsum hs,hsum hs'⟩
  refine (congrArg (HasSum · _) (funext fun p => ?_)).mp
    (hasSum_sum fun i _ => hF i x ω hω ω' hω' J)
  simp only [contract,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end SeparatedCaps
end Curvature.Angular.Assembled
