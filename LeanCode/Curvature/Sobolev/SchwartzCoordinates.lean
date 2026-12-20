import Curvature.Sobolev.Directional
import Curvature.Sobolev.Coordinates

/-!
# Monomial and operator-norm descriptions of Schwartz space

For `st:fd011-1:schwartz-coordinates` the proof keeps the empty derivative
tuple, expands a multilinear operator on an orthonormal basis, and groups
repeated coordinate indices into a multi-index by counting occurrences.
-/

noncomputable section

open Set
open scoped SchwartzMap ContDiff ENNReal

namespace Curvature.Sobolev

variable {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The basis vector in slot `j`. -/
def axis (j : Fin d) : Domain d := EuclideanSpace.single j 1

@[simp] theorem norm_axis (j : Fin d) : ‖axis j‖ = 1 := by simp [axis]

theorem sum_coord_axis (x : Domain d) : ∑ j, x j • axis j = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x

/-- Operator norm bounded by the sum over all ordered coordinate tuples. -/
theorem opNorm_le_sum_coords (T : Domain d [×n]→L[ℝ] E) :
    ‖T‖ ≤ ∑ j : Fin n → Fin d, ‖T (axis ∘ j)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have h : T v = ∑ j : Fin n → Fin d,
      (∏ i, v i (j i)) • T (axis ∘ j) := by
    calc
      _ = T.toMultilinearMap (fun i ↦ ∑ j, v i j • axis j) := by
        simp_rw [sum_coord_axis]
        rfl
      _ = _ := by
        rw [T.toMultilinearMap.map_sum (fun (i : Fin n) (j : Fin d) ↦ v i j • axis j)]
        exact Finset.sum_congr rfl fun j _ ↦
          T.toMultilinearMap.map_smul_univ (fun i ↦ v i (j i)) (axis ∘ j)
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ PiLp.norm_apply_le (v i) (j i))
    (norm_nonneg _)

/-- The multiplicity of each coordinate index. -/
def multiplicity (l : List (Fin d)) : MultiIndex d := fun j ↦ l.count j

theorem coordinateDirections_perm (l : List (Fin d)) :
    (l.map axis).Perm (coordinateDirections (multiplicity l)) := by
  let sorted := (List.finRange d).flatMap fun j ↦ List.replicate (l.count j) j
  have hp : l.Perm sorted := by
    apply List.perm_iff_count.mpr
    intro j
    rw [show sorted = _ from rfl, List.count_flatMap,
      ← List.sum_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
    simp [List.count_replicate]
  simpa only [sorted, List.map_flatMap, List.map_replicate, axis,
    coordinateDirections, multiplicity] using hp.map axis

theorem iteratedFDeriv_coords {f : Domain d → E} (hf : ContDiff ℝ ∞ f)
    (j : Fin n → Fin d) (x : Domain d) :
    iteratedFDeriv ℝ n f x (axis ∘ j) =
      directional (coordinateDirections (multiplicity (List.ofFn j))) f x := by
  have hd : ContDiffOn ℝ n f Set.univ :=
    (hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffOn
  have he := directional_eq_iteratedFDeriv isOpen_univ hd le_rfl (axis ∘ j) (mem_univ x)
  dsimp only at he
  rw [← he, ← List.map_ofFn]
  exact directional_perm isOpen_univ hd (by simp)
    (coordinateDirections_perm (List.ofFn j)) (mem_univ x)

theorem norm_monomial_le (β : MultiIndex d) (x : Domain d) :
    ‖monomial β x‖ ≤ ‖x‖ ^ (∑ j, β j) := by
  rw [monomial, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) _

theorem monomial_single (k : ℕ) (j : Fin d) (x : Domain d) :
    monomial (Pi.single j k) x = x j ^ k := by
  unfold monomial
  rw [Finset.prod_eq_single j, Pi.single_eq_same]
  · intro i _ h
    rw [Pi.single_eq_of_ne h, pow_zero]
  · simp

theorem exists_control_coord [NeZero d] (x : Domain d) :
    ∃ j : Fin d, ‖x‖ ≤ d * ‖x j‖ := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  calc
    ‖x‖ = ‖∑ i, x i • axis i‖ := congrArg norm (sum_coord_axis x).symm
    _ ≤ ∑ i : Fin d, ‖x i • axis i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖x j‖ := Finset.sum_le_sum fun i hi ↦ by
      simpa only [norm_smul, norm_axis, mul_one] using hj i hi
    _ = _ := by simp

/-- The bounds of `st:fourier:conventions` (3), stated directly for
coordinate derivatives of an ambient function. -/
def MonomialDecay (f : Domain d → E) : Prop :=
  ∀ α β : MultiIndex d, ∃ C : ℝ, ∀ x,
    ‖monomial β x‖ * ‖directional (coordinateDirections α) f x‖ ≤ C

/-- Without taking `toReal` first, a non-Schwartz input can have infinite
seminorm. -/
def extendedSeminorm (k n : ℕ) (f : Domain d → E) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖)

theorem le_extendedSeminorm (k n : ℕ) (f : Domain d → E) (x : Domain d) :
    ENNReal.ofReal (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) ≤ extendedSeminorm k n f :=
  le_iSup (fun y : Domain d ↦ ENNReal.ofReal
    (‖y‖ ^ k * ‖iteratedFDeriv ℝ n f y‖)) x

theorem extendedSeminorm_schwartz (k n : ℕ) (f : 𝓢(Domain d, E)) :
    extendedSeminorm k n f = ENNReal.ofReal (SchwartzMap.seminorm ℝ k n f) := by
  have hu : extendedSeminorm k n f ≤ ENNReal.ofReal (SchwartzMap.seminorm ℝ k n f) :=
    iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (SchwartzMap.le_seminorm ℝ k n f x)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine hu.antisymm ((ENNReal.ofReal_le_iff_le_toReal ht).mpr ?_)
  exact SchwartzMap.seminorm_le_bound ℝ k n f ENNReal.toReal_nonneg fun x ↦
    (ENNReal.ofReal_le_iff_le_toReal ht).mp (le_extendedSeminorm k n f x)

theorem schwartz_monomialDecay (f : 𝓢(Domain d, E)) : MonomialDecay (f : Domain d → E) := by
  intro α β
  let vs := coordinateDirections α
  let k := ∑ j, β j
  refine ⟨SchwartzMap.seminorm ℝ k vs.length f, fun x ↦ ?_⟩
  have he := directional_eq_iteratedFDeriv isOpen_univ (f.smooth vs.length).contDiffOn
    le_rfl vs.get (mem_univ x)
  rw [List.ofFn_get] at he
  have hu : ‖directional vs f x‖ ≤ ‖iteratedFDeriv ℝ vs.length f x‖ := by
    have hu := (iteratedFDeriv ℝ vs.length f x).le_opNorm vs.get
    have hnorm : ∀ i, ‖vs.get i‖ = 1 := by
      intro i
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (vs.get_mem i)
      rw [(List.mem_replicate.mp hj).2]
      exact norm_axis j
    rw [he]
    simpa only [hnorm, Finset.prod_const_one, mul_one] using hu
  exact (mul_le_mul (norm_monomial_le β x) hu (norm_nonneg _) (by positivity)).trans
    (SchwartzMap.le_seminorm ℝ k vs.length f x)

/-- A finite collection of coordinate bounds gives one operator-norm bound.
The chosen coordinate in `exists_control_coord` is allowed to vary with `x`. -/
theorem MonomialDecay.decay [NeZero d] {f : Domain d → E}
    (h : MonomialDecay f) (hf : ContDiff ℝ ∞ f) (k n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  choose C hC using h
  let M := fun (j : Fin n → Fin d) (i : Fin d) ↦
    |C (multiplicity (List.ofFn j)) (Pi.single i k)|
  refine ⟨(d : ℝ) ^ k * ∑ j, ∑ i, M j i, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_control_coord x
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi k)
    (opNorm_le_sum_coords (iteratedFDeriv ℝ n f x)) (norm_nonneg _) (by positivity)).trans
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [iteratedFDeriv_coords hf j x]
  have hb := hC (multiplicity (List.ofFn j)) (Pi.single i k) x
  rw [monomial_single, norm_pow] at hb
  exact (hb.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := M j) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

def MonomialDecay.toSchwartz [NeZero d] {f : Domain d → E}
    (h : MonomialDecay f) (hf : ContDiff ℝ ∞ f) : 𝓢(Domain d, E) :=
  ⟨f, hf, h.decay hf⟩

/-- `st:fd011-1:schwartz-coordinates`. This equivalence justifies using
mathlib's bundled Schwartz type for both Fourier transforms. -/
theorem schwartz_coordinates [NeZero d] {f : Domain d → E} (hf : ContDiff ℝ ∞ f) :
    MonomialDecay f ↔ ∀ k n, extendedSeminorm k n f < ⊤ := by
  constructor
  · intro h k n
    change extendedSeminorm k n (h.toSchwartz hf) < ⊤
    rw [extendedSeminorm_schwartz]
    exact ENNReal.ofReal_lt_top
  · intro h
    have hb : ∀ k n, ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
      fun k n ↦ ⟨_, fun x ↦ (ENNReal.ofReal_le_iff_le_toReal (h k n).ne).mp (le_extendedSeminorm k n f x)⟩
    exact schwartz_monomialDecay ⟨f, hf, hb⟩

end Curvature.Sobolev
