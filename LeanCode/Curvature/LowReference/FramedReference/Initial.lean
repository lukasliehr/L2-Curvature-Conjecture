import Curvature.LowReference.Development.Basic
import Curvature.LowReference.Forcing.Represent
import Curvature.Strategy.Small

/-!
# The initial frame of a smooth potential

For `st:a30-framed-reference:windows`. The classical derivatives of the smooth normalized potential
represent its weak derivatives and are continuous up to the initial leaf. Their restrictions are
therefore the one-sided traces in the condition (S5). The square sums split into the normal and the
spatial derivatives, so the sum in (S5) and the instantaneous terms of (B1), (B3) and (B4) are at
most `N_init`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.FramedReference

open DivCurl (arrayNorm)
open Selected (initialSum)
open Strategy (Pair Slab)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u

variable {S : Slab.{u}}

theorem start_continuous : Continuous fun z : S.Leaf S.zero => S.X (0,z) :=
  S.home.continuous.comp (Continuous.prodMk_right S.zero)

section Arrays

variable {κ : Type*} [Fintype κ] {U : κ → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a))

theorem smooth_length (hU : ∀ a, SmoothScalar A₄ (U a)) : Continuous (S.len U) :=
  S.len_continuous fun a => (hU a).mdifferentiable.continuous

theorem slice_split {F G H : S.M → ℝ} (hG : Continuous G) (hH : Continuous H)
    (h₁ : ∀ p, 0 ≤ G p) (h₂ : ∀ p, 0 ≤ H p) (h : ∀ p, F p ^ 2 = G p ^ 2 + H p ^ 2) :
    S.slice 2 F 0 ≤ S.slice 2 G 0 + S.slice 2 H 0 := by
  refine le_trans (eLpNorm_mono_real (g := fun z => G (S.X (0,z)) + H (S.X (0,z))) fun z => ?_)
    (eLpNorm_add_le (hG.comp start_continuous).aestronglyMeasurable
      (hH.comp start_continuous).aestronglyMeasurable one_le_two)
  refine abs_le_of_sq_le_sq ?_ (add_nonneg (h₁ _) (h₂ _))
  rw [h,add_sq]
  linarith [mul_nonneg (h₁ (S.X (0,z))) (h₂ (S.X (0,z)))]

include hU

/-- `‖𝛛U‖₂ ≤ ‖∂U‖₂ + ‖TU‖₂` on the initial leaf. -/
theorem full_slice : S.slice 2 (S.len (S.full U)) 0 ≤
    S.slice 2 (S.len (S.grad U)) 0 + S.slice 2 (S.len (S.time U)) 0 :=
  slice_split (smooth_length (Slab.grad_smooth hU)) (smooth_length (Slab.time_smooth hU))
    (S.len_nonneg _) (S.len_nonneg _) fun p => (S.full_sq U p).trans (add_comm _ _)

omit hU in
theorem grad_full_sq (U : κ → S.M → ℝ) (p : S.M) : S.len (S.grad (S.full U)) p ^ 2 =
    S.len (S.grad (S.grad U)) p ^ 2 + S.len (S.grad (S.time U)) p ^ 2 := by
  rw [S.len_sq,S.len_sq,S.len_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ,add_comm]
  rfl

/-- `‖∂𝛛U‖₂ ≤ ‖∂∂U‖₂ + ‖∂TU‖₂` on the initial leaf. -/
theorem grad_full_slice : S.slice 2 (S.len (S.grad (S.full U))) 0 ≤
    S.slice 2 (S.len (S.grad (S.grad U))) 0 + S.slice 2 (S.len (S.grad (S.time U))) 0 :=
  slice_split (smooth_length (Slab.grad_smooth (Slab.grad_smooth hU)))
    (smooth_length (Slab.grad_smooth (Slab.time_smooth hU))) (S.len_nonneg _) (S.len_nonneg _)
    (grad_full_sq U)

/-- The entries of a smooth array of finite norm are square integrable on the initial leaf. -/
theorem entry_two (h : S.slice 2 (S.len U) 0 < ⊤) (a : κ) :
    MemLp (fun z => U a (S.X (0,z))) 2 (S.μ S.zero) := by
  refine ⟨((hU a).mdifferentiable.continuous.comp start_continuous).aestronglyMeasurable,
    (eLpNorm_mono_real fun z => ?_).trans_lt h⟩
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => U a (S.X (0,z)) ^ 2) (fun a _ => sq_nonneg _)
    (Finset.mem_univ a)

end Arrays

variable {B : Fin 3 × Pair → S.M → ℝ} (hB : S.SmoothPotential B)

private theorem sum_first {a b c d e f g h i j k : ℝ≥0∞} :
    b + (c + d) + f + i + (j + k) ≤ a + b + c + d + e + f + g + h + i + j + k := by
  have he : a + b + c + d + e + f + g + h + i + j + k =
      b + (c + d) + f + i + (j + k) + (a + e + g + h) := by ring
  rw [he]
  exact le_self_add

private theorem sum_second {a b c d e f g h i j k : ℝ≥0∞} :
    a + (b + (c + d)) + (e + f + g + h) ≤ a + b + c + d + e + f + g + h + i + j + k := by
  have he : a + b + c + d + e + f + g + h + i + j + k =
      a + (b + (c + d)) + (e + f + g + h) + (i + j + k) := by ring
  rw [he]
  exact le_self_add

include hB in
/-- The condition (S5) on the whole slab. The potential is the smooth one and the traces are the
restrictions of its classical derivatives. -/
theorem initial_frame {δ : ℝ} (h : initialSum S B ≤ ENNReal.ofReal δ) :
    S.InitialFrame S.τ B (fun a z => S.grad B a (S.X (0,z)))
      (fun a z => S.grad (S.full B) a (S.X (0,z))) δ := by
  have hz : (0:ℝ) ∈ Icc 0 S.τ := ⟨le_rfl,S.positive.le⟩
  have hA : ∀ a, SmoothScalar A₄ (S.A a) := S.A_smooth
  have ht {F : S.M → ℝ} (hF : SmoothScalar A₄ F) :
      S.Trace (Ioo 0 S.τ) 0 F fun z => F (S.X (0,z)) :=
    S.trace_of_continuous le_rfl hz hF.mdifferentiable.continuous.continuousOn Ioo_subset_Icc_self
  have hb : S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 +
      S.slice 2 (S.len (S.grad S.A₀)) 0 + S.slice 2 (S.len (S.grad B)) 0 +
      S.slice 2 (S.len (S.grad (S.full B))) 0 ≤ ENNReal.ofReal δ :=
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (full_slice hA)) le_rfl) le_rfl)
      (grad_full_slice hB.smooth)).trans (sum_first.trans h)
  have hf : S.slice 2 (S.len (S.grad B)) 0 < ⊤ :=
    ((le_add_left le_rfl).trans ((le_add_right le_rfl).trans hb)).trans_lt ENNReal.ofReal_lt_top
  have hg : S.slice 2 (S.len (S.grad (S.full B))) 0 < ⊤ :=
    ((le_add_left le_rfl).trans hb).trans_lt ENNReal.ofReal_lt_top
  exact {
    potential := hB.potential
    first := fun a => ⟨_,Slab.represents_d (hB.smooth a.2) a.1.succ,
      ht (Slab.grad_smooth hB.smooth a)⟩
    second := fun a => ⟨_,Slab.represents_dd (hB.smooth a.2.2) a.1.succ a.2.1,
      ht (Slab.grad_smooth (Slab.full_smooth hB.smooth) a)⟩
    first_two := entry_two (Slab.grad_smooth hB.smooth) hf
    second_two := entry_two (Slab.grad_smooth (Slab.full_smooth hB.smooth)) hg
    bound := hb }

/-- The instantaneous terms of (B1), (B3) and (B4) at zero are at most `N_init`. -/
theorem instantaneous_le : S.slice 2 (S.len S.R) 0 +
    (S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0) +
    (S.slice 4 (S.len S.A₀) 0 + S.slice 2 (S.len (S.grad S.A₀)) 0 +
      S.slice 3 (S.len (S.grad S.A₀)) 0 + S.slice (3 / 2) (S.len (S.grad (S.grad S.A₀))) 0) ≤
        initialSum S B :=
  (add_le_add (add_le_add le_rfl (add_le_add le_rfl (full_slice S.A_smooth))) le_rfl).trans
    sum_second

end Curvature.LowReference.FramedReference
