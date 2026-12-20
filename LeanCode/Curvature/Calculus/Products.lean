import Curvature.Calculus.Composition
import Curvature.Sobolev.Directional
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform estimates for finite products and compositions

Lemma 42.3 (`st:fm053-1:smooth-calculus`). Finite products include the
empty evaluation. A derivative bound in this file always includes order
zero on the specified set.
-/

open Filter Set Finset
open scoped ContDiff

noncomputable section

namespace Curvature.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {x : E}

private theorem finite_le (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl m

theorem directional_composition {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {O : Set E} {U : Set H} {f : H → F} {g : E → H}
    (ho : IsOpen O) (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g O) (hm : MapsTo g O U) (hx : x ∈ O) (v : Fin m → E) :
    Sobolev.directional (List.ofFn v) (f ∘ g) x =
      ∑ π : OrderedFinpartition m, iteratedFDeriv ℝ π.length f (g x)
        (fun i => Sobolev.directional (List.ofFn (v ∘ π.emb i)) g x) := by
  rw [Sobolev.directional_eq_iteratedFDeriv ho ((hf.comp hg hm).of_le (finite_le m)) le_rfl v hx]
  refine (composition_on ho hu hf hg hm hx v).trans (sum_congr rfl fun π _ => ?_)
  apply congrArg
  funext i
  exact (Sobolev.directional_eq_iteratedFDeriv ho (hg.of_le (finite_le m))
    (π.partSize_le i) (v ∘ π.emb i) hx).symm

section Evaluation

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {u : ∀ i, E → G i}

/-- The product norm used here is the maximum of the component norms.
A finite sum of nonnegative input bounds suffices, even for an empty index. -/
theorem pi_derivative_bound (hu : ∀ i, ContDiffAt ℝ m (u i) x) {C : ι → ℝ}
    (hc : ∀ i, ‖iteratedFDeriv ℝ m (u i) x‖ ≤ C i) :
    ‖iteratedFDeriv ℝ m (fun y i => u i y) x‖ ≤ ∑ i, C i := by
  have hn (i : ι) : 0 ≤ C i := (norm_nonneg _).trans (hc i)
  have h : ContDiffAt ℝ m (fun y i => u i y) x := contDiffAt_pi.mpr hu
  refine ContinuousMultilinearMap.opNorm_le_bound (sum_nonneg fun i _ => hn i) fun v => ?_
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sum_nonneg fun i _ => hn i)
    (prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro i
  have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := G) i).iteratedFDeriv_comp_left h
    (i := m) le_rfl
  change ‖((ContinuousLinearMap.proj (R := ℝ) (φ := G) i).compContinuousMultilinearMap
    (iteratedFDeriv ℝ m (fun y i => u i y) x)) v‖ ≤ _
  rw [← hi]
  exact ((iteratedFDeriv ℝ m (u i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hc i).trans (single_le_sum (fun j _ => hn j) (mem_univ i)))
      (prod_nonneg fun _ _ => norm_nonneg _))

/-- Uniform finite-order estimate depending only on the arity, the fixed
operator norm and the input bounds through the requested order. -/
theorem multilinear_bound (A : ContinuousMultilinearMap ℝ G F)
    (hu : ∀ i, ContDiffAt ℝ m (u i) x) {C : ι → ℕ → ℝ}
    (hc : ∀ i j, j ≤ m → ‖iteratedFDeriv ℝ j (u i) x‖ ≤ C i j) :
    let B := fun j => ∑ i, C i j
    let L := fun j => (Nat.descFactorial (Fintype.card ι) j : ℝ) * ‖A‖ *
      (B 0) ^ (Fintype.card ι - j)
    ‖iteratedFDeriv ℝ m (fun y => A (fun i => u i y)) x‖ ≤
      ∑ π : OrderedFinpartition m, L π.length * ∏ i, B (π.partSize i) := by
  let U := fun y i => u i y
  let B := fun j => ∑ i, C i j
  have hU : ContDiffAt ℝ m U x := contDiffAt_pi.mpr hu
  have hi (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j U x‖ ≤ B j :=
    pi_derivative_bound (fun i => (hu i).of_le (by exact_mod_cast hj)) (fun i => hc i j hj)
  have hv : ‖U x‖ ≤ B 0 := by simpa only [norm_iteratedFDeriv_zero] using hi 0 (Nat.zero_le _)
  dsimp only
  apply chain_bound (f := A) (g := U) (B := B)
    (A := fun j => (Nat.descFactorial (Fintype.card ι) j : ℝ) * ‖A‖ * (B 0) ^ (Fintype.card ι - j))
    A.contDiff.contDiffAt hU
  · intro j _
    exact (A.norm_iteratedFDeriv_le j _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity))
  · exact fun j _ hj => hi j hj

end Evaluation

/-- A quantitative bound exists at each order on the specified set. -/
def BoundedJets (f : E → F) (s : Set E) : Prop :=
  ∃ A : ℕ → ℝ, ∀ n : ℕ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ A n

theorem BoundedJets.const (y : F) (s : Set E) : BoundedJets (fun _ => y) s := by
  refine ⟨fun _ => ‖y‖, fun n x _ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
  · simp [iteratedFDeriv_const_of_ne hn.ne']

theorem BoundedJets.linear {s : Set E} (hs : Bornology.IsBounded s) (L : E →L[ℝ] F) :
    BoundedJets L s := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine ⟨fun _ => max ‖L‖ (‖L‖ * R), fun n x hx => ?_⟩
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg L)).trans
      (le_max_right _ _))
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L by
      funext y; exact L.hasFDerivAt.fderiv]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero]
      exact le_max_left _ _
    · rw [iteratedFDeriv_const_of_ne hn.ne']
      simp only [Pi.zero_apply, norm_zero]
      exact (norm_nonneg L).trans (le_max_left _ _)

theorem BoundedJets.multilinear {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (A : ContinuousMultilinearMap ℝ G F) (u : ∀ i, E → G i)
    {O S : Set E} (ho : IsOpen O) (hs : S ⊆ O)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) O) (hb : ∀ i, BoundedJets (u i) S) :
    ContDiffOn ℝ ∞ (fun x => A (fun i => u i x)) O ∧
      BoundedJets (fun x => A (fun i => u i x)) S := by
  choose C hC using hb
  refine ⟨A.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hu), ?_⟩
  let B := fun j => ∑ i, C i j
  let L := fun j => (Nat.descFactorial (Fintype.card ι) j : ℝ) * ‖A‖ *
      (B 0) ^ (Fintype.card ι - j)
  exact ⟨fun n => ∑ π : OrderedFinpartition n, L π.length * ∏ i, B (π.partSize i),
    fun n x hx => multilinear_bound A (fun i =>
      ((hu i).of_le (finite_le n)).contDiffAt (ho.mem_nhds (hs hx))) (fun i j _ => hC i j x hx)⟩

theorem BoundedJets.add {f g : E → F} {O S : Set E} (ho : IsOpen O) (hs : S ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (bf : BoundedJets f S) (bg : BoundedJets g S) : BoundedJets (f + g) S := by
  obtain ⟨A, hA⟩ := bf
  obtain ⟨B, hB⟩ := bg
  refine ⟨fun n => A n + B n, fun n x hx => ?_⟩
  rw [iteratedFDeriv_add_apply ((hf.of_le (finite_le n)).contDiffAt (ho.mem_nhds (hs hx)))
    ((hg.of_le (finite_le n)).contDiffAt (ho.mem_nhds (hs hx)))]
  exact (norm_add_le _ _).trans (add_le_add (hA n x hx) (hB n x hx))

theorem BoundedJets.sum {ι : Type*} (I : Finset ι) (f : ι → E → F) {O S : Set E}
    (ho : IsOpen O) (hs : S ⊆ O) (hf : ∀ i ∈ I, ContDiffOn ℝ ∞ (f i) O)
    (bf : ∀ i ∈ I, BoundedJets (f i) S) :
    ContDiffOn ℝ ∞ (∑ i ∈ I, f i) O ∧ BoundedJets (∑ i ∈ I, f i) S := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨contDiffOn_const, BoundedJets.const 0 S⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    obtain ⟨h, b⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => bf j (mem_insert_of_mem hj))
    exact ⟨(hf i (mem_insert_self _ _)).add h,
      BoundedJets.add ho hs (hf i (mem_insert_self _ _)) h (bf i (mem_insert_self _ _)) b⟩

theorem BoundedJets.comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {O S : Set E} {U : Set H} {f : H → F} {g : E → H}
    (ho : IsOpen O) (hu : IsOpen U) (hs : S ⊆ O) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g O) (hm : MapsTo g O U)
    (bf : BoundedJets f (g '' S)) (bg : BoundedJets g S) :
    ContDiffOn ℝ ∞ (f ∘ g) O ∧ BoundedJets (f ∘ g) S := by
  obtain ⟨A, hA⟩ := bf
  obtain ⟨B, hB⟩ := bg
  refine ⟨hf.comp hg hm, fun n => ∑ π : OrderedFinpartition n,
    A π.length * ∏ i, B (π.partSize i), fun n x hx => ?_⟩
  exact chain_bound ((hf.of_le (finite_le n)).contDiffAt (hu.mem_nhds (hm (hs hx))))
    ((hg.of_le (finite_le n)).contDiffAt (ho.mem_nhds (hs hx)))
    (fun j _ => hA j _ (mem_image_of_mem g hx)) (fun j _ _ => hB j x hx)

end Curvature.Calculus
