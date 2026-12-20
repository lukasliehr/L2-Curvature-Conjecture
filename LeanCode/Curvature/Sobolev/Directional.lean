import Curvature.Sobolev.WeakDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Commuting constant directions on an open set

The outermost derivative occupies the first slot. Adjacent swaps use
second-derivative symmetry only after differentiating the inner suffix.
The remaining outer derivatives use equality of germs on the open set.
-/

noncomputable section

open Set TopologicalSpace
open scoped Distributions Topology ContDiff

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set V} {f : V → E} {x : V} {n j k : ℕ} {vs ws : List V}

/-- Iterated ordinary differentiation of an ambient representative. -/
def directional : List V → (V → E) → V → E
  | [], g => g
  | v :: tail, g => fun y ↦ fderiv ℝ (directional tail g) y v

theorem directional_testD {Ω : Opens V} (φ : 𝓓(Ω, E)) (vs : List V) :
    directional vs φ = testD vs φ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext y
    rw [directional, ih, testD_cons]

theorem directional_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ j f U)
    (h : k + vs.length ≤ j) : ContDiffOn ℝ k (directional vs f) U := by
  induction vs generalizing k with
  | nil => exact hf.of_le (by simpa using h)
  | cons v vs ih =>
    have hg := ih (k := k + 1) (by simp only [List.length_cons] at h; omega)
    rw [directional]
    exact (hg.fderiv_of_isOpen hU (by simp : (k : ℕ∞ω) + 1 ≤ ((k + 1 : ℕ) : ℕ∞ω))).clm_apply
      contDiffOn_const

private theorem directional_swap (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hx : x ∈ U) (u v : V) :
    directional [u, v] f x = directional [v, u] f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen hU (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have he := (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  change fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u =
    fderiv ℝ (fun y ↦ fderiv ℝ f y u) x v
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const u)]
  simpa using he.eq u v

/-- `st:xb-031:commuting-partials`, permutation form for lists of length at
most the available differentiability order. -/
theorem directional_perm (hU : IsOpen U) (hf : ContDiffOn ℝ j f U)
    (h : vs.length ≤ j) (p : vs.Perm ws) :
    EqOn (directional vs f) (directional ws f) U := by
  induction p with
  | nil => exact fun _ _ ↦ rfl
  | cons v p ih =>
    have hi := ih ((Nat.le_succ _).trans h)
    intro x hx
    exact congrArg (fun T : V →L[ℝ] E ↦ T v) (hi.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  | swap u v tail =>
    have hg : ContDiffOn ℝ 2 (directional tail f) U := by
      simpa using directional_contDiffOn (vs := tail) (k := 2) hU hf
        (by simp only [List.length_cons] at h; omega)
    exact fun x hx ↦ directional_swap hU hg hx v u
  | trans p q hp hq => exact (hp h).trans (hq (p.length_eq ▸ h))

/-- The order on the list agrees with mathlib's order of multilinear slots. -/
theorem directional_eq_iteratedFDeriv (hU : IsOpen U) (hf : ContDiffOn ℝ j f U)
    (hn : n ≤ j) (v : Fin n → V) :
    EqOn (directional (List.ofFn v) f) (fun x ↦ iteratedFDeriv ℝ n f x v) U := by
  induction n with
  | zero =>
    intro x _
    dsimp only
    rw [List.ofFn_zero, directional, iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro x hx
    have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (show n < j from hn))
    have he := (ih (Nat.le_of_succ_le hn) (Fin.tail v)).eventuallyEq_of_mem (hU.mem_nhds hx)
    dsimp only
    rw [List.ofFn_succ, directional, hd.iteratedFDeriv_succ_apply_left']
    exact congrArg (fun T : V →L[ℝ] E ↦ T (v 0)) he.fderiv_eq

/-- Both conclusions of `st:xb-031:commuting-partials`, including `n = 0`. -/
theorem commuting_partials (hU : IsOpen U) (hf : ContDiffOn ℝ j f U)
    (hn : n ≤ j) (v : Fin n → V) (σ : Equiv.Perm (Fin n)) (hx : x ∈ U) :
    directional (List.ofFn v) f x = iteratedFDeriv ℝ n f x v ∧
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  have he := directional_eq_iteratedFDeriv hU hf hn v hx
  refine ⟨he, ?_⟩
  exact ((directional_eq_iteratedFDeriv hU hf hn (v ∘ σ) hx).symm.trans
    (directional_perm hU hf (by simpa using hn) (σ.ofFn_comp_perm v) hx)).trans he

end Curvature.Sobolev
